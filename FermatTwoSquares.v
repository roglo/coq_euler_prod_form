Set Nested Proofs Allowed.
From Stdlib Require Import Utf8 Arith SetoidList.
Import List.ListNotations.
Import Init.Nat.

Require Import RingLike.Core.
Require Import RingLike.IterAdd.
Require Import RingLike.IterMul.
Require Import RingLike.IterAnd.
Require Import RingLike.Nat_algebra.

Require Import Misc Primes.

Definition List_uniq_fold {A} (eq : A → A → bool) a lb :=
  match lb with
  | b :: lb' => if eq a b then b :: lb' else a :: b :: lb'
  | [] => [a]
  end.

Definition List_uniq {A} (eq : A → A → bool) (la : list A) :=
  List.fold_right (List_uniq_fold eq) [] la.

Definition List_regroup {A} (eq : A → A → bool) (la : list A) :=
  List.fold_right
    (λ a lb,
       match lb with
       | (b, k) :: lb' =>
           if eq a b then (b, S k) :: lb' else (a, 1) :: (b, k) :: lb'
       | [] =>
           [(a, 1)]
       end)
    [] la.

Definition List_expand {A} (la : list (A * nat)) :=
  List.flat_map (λ pk, List.repeat (fst pk) (snd pk)) la.

Definition prime_decomp_with_power n := List_regroup Nat.eqb (prime_decomp n).

Theorem fold_list_regroup {A} (eq : A → A → bool) :
  ∀ (la : list A),
  List.fold_right
    (λ (a : A) (lb : list (A * nat)),
       match lb with
       | [] => [(a, 1)]
       | (b, k) :: lb' =>
           if eq a b then (b, S k) :: lb' else (a, 1) :: (b, k) :: lb'
       end)
    [] la =
  List_regroup eq la.
Proof. easy. Qed.

Theorem list_regroup_nil_iff {A} eq : ∀ (la : list A),
  List_regroup eq la = [] ↔ la = [].
Proof.
intros.
induction la as [| a]; [ easy | ].
cbn.
split; [ | easy ].
rewrite fold_list_regroup.
intros H1; exfalso.
remember (List_regroup eq la) as lb eqn:Hlb.
symmetry in Hlb.
destruct lb as [| (b, n)]; [ easy | ].
now destruct (eq a b).
Qed.

Theorem prime_decomp_prod_all : ∀ n, n ≠ 0 → ∏ (p ∈ prime_decomp n), p = n.
Proof.
intros * Hnz.
specialize (prime_decomp_prod n Hnz) as H1.
progress unfold Utils.iter_list.
replace rngl_mul with Nat.mul by easy.
replace rngl_one with 1 by easy.
easy.
Qed.

Theorem fold_list_expand {A} :
  ∀ (la : list (A * _)),
  List.flat_map (λ pk, List.repeat (fst pk) (snd pk)) la = List_expand la.
Proof. easy. Qed.

Definition List_Forall_bool {A} (f : A → bool) l := ⋀ (x ∈ l), f x.

Definition is_primitive_root p g :=
  ⋀ (q ∈ List_uniq Nat.eqb (prime_decomp (p - 1))),
    negb (Nat_pow_mod g ((p - 1) / q) p =? 1).

Definition two_squ_resolvable pd :=
  ⋀ (pk ∈ pd),
    let '(p, k) := pk in
    negb (Nat.eqb (p mod 4) 3) || Nat.even k.

Fixpoint primitive_root_loop it p g :=
  match it with
  | 0 => 0
  | S it' =>
      if is_primitive_root p g then g
      else primitive_root_loop it' p (S g)
  end.

Definition primitive_root p := primitive_root_loop p p 2.

Definition sqrt_opp_1_mod p :=
  let g := primitive_root p in
  Nat_pow_mod g ((p - 1) / 4) p.

Definition Nat_diff a b := if a <? b then b - a else a - b.

Definition sort_pair {A} (leb : A → A → bool) '(a, b) :=
  if leb a b then (b, a) else (a, b).

Definition compare_sol {A} (s1 s2 : _ * A) := fst s2 <=? fst s1.

Definition diophante pab pcd :=
  let '(a, b) := pab in
  let '(c, d) := pcd in
  (* (a²+b²)(c²+d²) = (ad+bc)²+(ac-bd)² = (ad-bc)²+(ac+bd)² *)
  let ac := a * c in
  let ad := a * d in
  let bc := b * c in
  let bd := b * d in
  let x1 := ad + bc in
  let y1 := Nat_diff ac bd in
  let x2 := Nat_diff ad bc in
  let y2 := ac + bd in
  (sort_pair Nat.leb (x1, y1), sort_pair Nat.leb (x2, y2)).

(* a² / b *)
Definition squ_div a b := a² / b.

Definition int_mul_mod a b c := a * b mod c.
Definition mul_add_div a b c d := (a * b + c) / d.
Definition mul_sub_div a b c d := (a * b - c) / d.

Fixpoint resolve_2sq_from_list i m xyl :=
  match xyl with
  | (x, y) :: xyl' =>
      if (x + int_mul_mod i y m) mod m =? 0 then
        (* p=((y-ix)/m)²+((x+iy)/m)² *)
        let a := mul_sub_div i x y m in
        let b := mul_add_div i y x m in
        (a, b)
      else if (y + int_mul_mod i x m) mod m =? 0 then
        (* p=((y+ix)/m)²+((x-iy)/m)² *)
        let a := mul_add_div i x y m in
        let b := mul_sub_div i y x m in
        (a, b)
      else
        resolve_2sq_from_list i m xyl'
  | [] =>
      (13, 13)
  end.

Record sol := { sol_ab : (nat * nat); sol_pow : nat }.

Fixpoint all_exp sol1 e rev_rl :=
  match e with
  | 0 | 1 => rev_rl
  | S e' => all_exp sol1 e' ({| sol_ab := sol1; sol_pow := e-1 |} :: rev_rl)
  end.

Definition all_all_exp rl :=
  List.fold_left
    (λ rev_rl r,
       let sol1 := sol_ab r in
       let e := sol_pow r in
       all_exp sol1 e (r :: rev_rl))
    rl [].

Definition merge_by_diophante sol1 sl sol2 :=
  let (sol1, sol2) := diophante sol1 sol2 in
  sort_pair Nat.leb sol1 :: sort_pair Nat.leb sol2 :: sl.

Definition merge_solution sol_list r :=
  let sol1 := sol_ab r in
  let e := sol_pow r in
  match sol_list with
  | [] => [sort_pair Nat.leb sol1]
  | _ =>
      let sl := List.fold_left (merge_by_diophante sol1) sol_list [] in
      List_uniq (λ s1 s2, fst s1 =? fst s2) (isort compare_sol sl)
  end.

Definition solutions rl :=
  List.fold_left merge_solution (all_all_exp rl) [].

Fixpoint resolve_2sq_for_prime_4k_1_or_2_loop it p :=
  match it with
  | 0 => (0, 0)
  | S it' =>
      let i := sqrt_opp_1_mod p in
      (* i²+1 ≡ 0 (mod p) *)
      (* i²+1 = m * p *)
      let j := min i (p - i) in
      let m := squ_div j p + 1 in
      if m =? 1 then (j, 1)
      else
        let pd := prime_decomp_with_power m in
        let rl :=
          List.map
            (λ pe,
               let '(p, e) := pe in
               {| sol_ab := resolve_2sq_for_prime_4k_1_or_2_loop it' p;
                  sol_pow := e |})
            pd
        in
        let xyl := solutions rl in
        resolve_2sq_from_list j m xyl
  end.

Definition resolve_2sq_for_prime_4k_1_or_2 p :=
  resolve_2sq_for_prime_4k_1_or_2_loop p p.

Definition resolve_2sq_for_prime_4k_1_or_2_with_pow pe :=
  let p := fst pe in
  let e := snd pe in
  if p mod 4 =? 3 then {| sol_ab := (p, 0); sol_pow := e / 2 |}
  else {| sol_ab := resolve_2sq_for_prime_4k_1_or_2 p; sol_pow := e |}.

Definition has_3_mod_4_at_odd_power pd :=
  existsb (λ pk, ((fst pk mod 4 =? 3) && (snd pk mod 2 =? 1))%bool) pd.

Definition resolve_2sq n :=
  if n =? 0 then [(0, 0)]
  else if n =? 1 then [(1, 0)]
  else
    let pd := prime_decomp_with_power n in
    if has_3_mod_4_at_odd_power pd then []
    else
      let rl := List.map resolve_2sq_for_prime_4k_1_or_2_with_pow pd in
      solutions rl.

Theorem List_uniq_nil_iff :
  ∀ A (eq : A → A → bool) la,
  List_uniq eq la = [] ↔ la = [].
Proof.
intros.
split; intros Hla; [ | now subst la ].
destruct la as [| a]; [ easy | exfalso ].
cbn in Hla.
destruct (fold_right _ _ _) as [| b]; [ easy | ].
cbn in Hla.
now destruct (eq a b).
Qed.

Theorem isort_insert_not_nil : ∀ A rel (a : A) la, isort_insert rel a la ≠ [].
Proof.
intros * Hla.
induction la as [| b]; [ easy | ].
cbn in Hla.
now destruct (rel a b).
Qed.

Theorem isort_nil_iff : ∀ A rel (la : list A), isort rel la = [] ↔ la = [].
Proof.
intros.
split; intros Hla; [ | now subst la ].
induction la as [| a]; [ easy | exfalso ].
cbn in Hla.
now apply isort_insert_not_nil in Hla.
Qed.

Theorem fold_left_nil_iff :
  ∀ A B (f : list A → B → list A) la lb,
  (∀ la b, f la b ≠ [])
  → List.fold_left f la lb = [] ↔ la = [] ∧ lb = [].
Proof.
intros * Hf.
split; intros Hla; [ | now destruct Hla; subst la lb ].
revert lb Hla.
induction la as [| a]; intros. {
  split; [ easy | ].
  now destruct lb.
}
exfalso.
cbn in Hla.
apply IHla in Hla.
now specialize (Hf lb a).
Qed.

Theorem fold_left_merge_by_diophante_nil_iff :
  ∀ la lb s,
  List.fold_left (merge_by_diophante s) la lb = [] ↔ la = [] ∧ lb = [].
Proof.
intros.
apply fold_left_nil_iff.
intros lc b.
progress unfold merge_by_diophante.
now destruct (diophante s b).
Qed.

Theorem fold_left_merge_solutions_nil_iff :
  ∀ rl sl, fold_left merge_solution rl sl = [] ↔ rl = [] ∧ sl = [].
Proof.
intros.
apply fold_left_nil_iff.
intros la b.
clear rl sl.
progress unfold merge_solution.
induction la as [| a]; [ easy | ].
intros Hrl.
apply List_uniq_nil_iff in Hrl.
apply isort_nil_iff in Hrl.
cbn in Hrl.
apply fold_left_merge_by_diophante_nil_iff in Hrl.
destruct Hrl as (H1, Hrl); subst la.
progress unfold merge_by_diophante in Hrl.
now destruct (diophante (sol_ab b) a).
Qed.

Theorem all_exp_nil_iff : ∀ sol1 e rl,
  all_exp sol1 e rl = [] ↔ e ≤ 1 ∧ rl = [].
Proof.
intros.
split; intros Ha. {
  destruct e; [ easy | ].
  destruct e; [ easy | exfalso ].
  revert rl Ha.
  induction e; intros; [ easy | ].
  remember (S (S e)) as a; cbn in Ha; subst a.
  now apply IHe in Ha.
}
destruct Ha as (He, Hrl); subst rl; cbn.
destruct e; [ easy | ].
destruct e; [ easy | ].
now apply Nat.succ_le_mono in He.
Qed.

Theorem solutions_nil_iff : ∀ rl, solutions rl = [] ↔ rl = [].
Proof.
intros.
progress unfold solutions.
split; intros Hrl; [ | now subst rl ].
apply fold_left_merge_solutions_nil_iff in Hrl.
destruct Hrl as (Hrl, _).
induction rl as [| r]; [ easy | exfalso ].
cbn in Hrl.
apply fold_left_nil_iff in Hrl. {
  destruct Hrl as (H1, Hrl); subst rl.
  now apply all_exp_nil_iff in Hrl.
}
intros * H1.
now apply all_exp_nil_iff in H1.
Qed.

Theorem List_existsb_not_exists :
  ∀ A (f : A → bool) (l : list A),
  existsb f l = false ↔ ∀ x : A, x ∈ l → f x = false.
Proof.
intros.
split; intros Hf. {
  intros x Hx.
  apply Bool.not_true_iff_false in Hf.
  apply Bool.not_true_iff_false.
  intros H; apply Hf; clear Hf.
  apply existsb_exists.
  now exists x.
}
apply Bool.not_true_iff_false.
intros H.
apply existsb_exists in H.
destruct H as (x & Hxl & Hx).
apply Bool.not_false_iff_true in Hx.
now apply Hx, Hf.
Qed.

Theorem List_uniq_cons :
  ∀ a la,
  List_uniq Nat.eqb (a :: la) =
    match la with
    | [] => [a]
    | b :: _ =>
        if Nat.eqb a b then List_uniq Nat.eqb la
        else a :: List_uniq Nat.eqb la
    end.
Proof.
intros.
cbn.
destruct la as [| b]; [ easy | ].
remember (Nat.eqb a b) as ab eqn:Hab; symmetry in Hab.
destruct ab. {
  apply Nat.eqb_eq in Hab; subst b.
  cbn.
  remember (fold_right (List_uniq_fold Nat.eqb) [] la) as lb eqn:Hlb.
  clear la Hlb.
  destruct lb as [| b]; [ now cbn; rewrite Nat.eqb_refl | cbn ].
  remember (a =? b) as ab eqn:Hab; symmetry in Hab.
  destruct ab. {
    apply Nat.eqb_eq in Hab; subst b.
    now cbn; rewrite Nat.eqb_refl.
  }
  now cbn; rewrite Nat.eqb_refl.
}
cbn.
remember (fold_right (List_uniq_fold Nat.eqb) [] la) as lb.
clear la Heqlb.
destruct lb as [| c]; [ now cbn; rewrite Hab | cbn ].
remember (b =? c) as bc eqn:Hbc; symmetry in Hbc.
destruct bc. {
  apply Nat.eqb_eq in Hbc; subst c.
  now cbn; rewrite Hab.
}
now cbn; rewrite Hab.
Qed.

Theorem List_uniq_cons_cons_id :
  ∀ a la, List_uniq Nat.eqb (a :: a :: la) = List_uniq Nat.eqb (a :: la).
Proof.
intros.
rewrite List_uniq_cons.
now rewrite Nat.eqb_refl.
Qed.

Theorem in_List_uniq_iff :
  ∀ a la, a ∈ List_uniq Nat.eqb la ↔ a ∈ la.
Proof.
intros.
split; intros Ha. {
  revert a Ha.
  induction la as [| b]; intros; [ easy | ].
  rewrite List_uniq_cons in Ha.
  destruct la as [| c]; [ easy | ].
  cbn in Ha.
  remember (b =? c) as bc eqn:Hbc; symmetry in Hbc.
  destruct bc. {
    apply Nat.eqb_eq in Hbc; subst c.
    cbn in IHla.
    apply IHla in Ha.
    destruct Ha as [Ha| Ha]; [ now subst b; left | ].
    now right; right.
  }
  destruct Ha as [Ha| Ha]; [ now subst b; left | ].
  cbn in IHla.
  apply IHla in Ha.
  destruct Ha as [Ha| Ha]; [ now subst c; right; left | ].
  now right; right.
}
induction la as [| b]; [ easy | ].
destruct Ha as [Ha| Ha]. {
  subst b.
  rewrite List_uniq_cons.
  destruct la as [| b]; [ now left | ].
  remember (a =? b) as ab eqn:Hab; symmetry in Hab.
  destruct ab; [ | now left ].
  apply Nat.eqb_eq in Hab; subst b.
  now apply IHla; left.
}
rewrite List_uniq_cons.
destruct la as [| c]; [ easy | ].
remember (b =? c) as bc eqn:Hbc; symmetry in Hbc.
destruct bc; [ now apply IHla | ].
now right; apply IHla.
Qed.

Theorem Nat_add_mod_cancel_l :
  ∀ n m p q, p + n ≡ (p + m) mod q ↔ n ≡ m mod q.
Proof.
intros.
assert (H1 : ∀ n m, m ≤ n → p + n ≡ (p + m) mod q ↔ n ≡ m mod q). {
  intros.
  split; intros H1; cycle 1. {
    rewrite <- Nat.Div0.add_mod_idemp_r.
    rewrite H1.
    now rewrite Nat.Div0.add_mod_idemp_r.
  }
  do 2 rewrite (Nat.add_comm p) in H1.
  apply Nat_eq_mod_sub_0 in H1; cycle 1. {
    now apply Nat.add_le_mono_r.
  }
  rewrite Nat.sub_add_distr in H1.
  rewrite Nat_sub_sub_swap in H1.
  rewrite Nat.add_sub in H1.
  now apply Nat_eq_mod_sub_0.
}
destruct (le_dec m n) as [Hmn| Hmn]; [ now apply H1 | ].
apply Nat.nle_gt, Nat.lt_le_incl in Hmn.
split; intros H; symmetry in H |-*; [ | now apply H1 ].
now apply H1.
Qed.

Theorem Nat_add_mod_cancel_r :
  ∀ n m p q, n + p ≡ (m + p) mod q ↔ n ≡ m mod q.
Proof.
intros.
do 2 rewrite (Nat.add_comm _ p).
apply Nat_add_mod_cancel_l.
Qed.

Theorem Nat_sub_mod :
  ∀ a b c,
  b ≤ a
  → b mod c ≤ a mod c
  → a - b ≡ (a mod c - b mod c) mod c.
Proof.
intros * Hba Hbac.
destruct (Nat.eq_dec c 0) as [Hcz| Hcz]; [ now subst c | ].
rewrite (Nat.div_mod a c Hcz) at 1.
rewrite (Nat.div_mod b c Hcz) at 1.
rewrite Nat.sub_add_distr.
rewrite Nat_sub_sub_swap.
rewrite <- Nat.add_sub_assoc; [ | easy ].
rewrite Nat.add_comm.
rewrite <- Nat.add_sub_assoc; cycle 1. {
  apply Nat.mul_le_mono_l.
  now apply Nat.Div0.div_le_mono.
}
rewrite <- Nat.mul_sub_distr_l.
now rewrite Nat_mod_add_r_mul_l.
Qed.

Theorem inv_mod_neq_0 : ∀ p, prime p → ∀ a, 1 ≤ a < p → inv_mod a p ≠ 0.
Proof.
intros * Hp * Hap.
intros H1.
apply (f_equal (Nat.mul a)) in H1.
rewrite Nat.mul_0_r in H1.
apply (f_equal (λ b, b mod p)) in H1.
rewrite Nat.Div0.mod_0_l in H1.
rewrite mul_inv_diag_r_mod in H1; [ easy | easy | ].
split; [ easy | ].
flia Hap.
Qed.

Definition _S p m := ∑ (x = 0, p - 1), x ^ m.

Theorem summation_power_eq_0_mod :
  ∀ p, prime p →
  ∀ m,
  1 ≤ m < p - 1
  → (∑ (x = 0, p - 1), x ^ m) ≡ 0 mod p.
Proof.
intros * Hp * Hmp.
progress fold (_S p m).
induction m as (m, IHm) using lt_wf_rec.
remember (∀ n, _) as x; subst x.
assert (Hps : p ^ S m = ∑ (x = 0, p - 1), ((S x)^(S m) - x^S m)). {
  rewrite rngl_summation_le_sub_distr; [ | easy | | easy | ]; cycle 1. {
    apply nat_ring_like_ord.
  } {
    intros i Hi.
    apply rngl_pow_le_mono_l; [ easy | easy | easy | ].
    apply Nat.leb_le.
    apply Nat.le_succ_diag_r.
  }
  rewrite (rngl_summation_rshift 1).
  rewrite Nat.add_0_r, Nat.add_comm.
  rewrite Nat.sub_add; [ | flia Hmp ].
  erewrite rngl_summation_eq_compat; cycle 1. {
    intros i  Hi.
    rewrite <- Nat.sub_succ_l; [ | easy ].
    now rewrite Nat_sub_succ_1.
  }
  remember (S m) as x; cbn; subst x.
  remember (∑ (i = 1, _), _) as x.
  rewrite rngl_summation_split_first; [ | easy ].
  subst x.
  rewrite nat_pow_of_rngl_power.
  rewrite Nat.pow_0_l; [ | easy ].
  rewrite Nat.add_0_l.
  rewrite rngl_summation_split_last; [ | flia Hmp ].
  rewrite (rngl_summation_shift 1); cycle 1. {
    split; [ now apply -> Nat.succ_le_mono | ].
    flia Hmp.
  }
  rewrite Nat_sub_succ_1.
  rewrite Nat.add_comm.
  erewrite rngl_summation_eq_compat; cycle 1. {
    intros i Hi.
    now rewrite Nat.add_comm, Nat.add_sub.
  }
  rewrite Nat.add_sub.
  now rewrite nat_pow_of_rngl_power.
}
assert (Hpb : p ^ S m = ∑ (k = 0, m), binomial (S m) k * _S p k). {
  progress unfold _S.
  erewrite rngl_summation_eq_compat; cycle 1. {
    intros i Hi.
    rewrite rngl_mul_summation_distr_l; [ | easy ].
    remember (∑ (x = _, _), _) as x in |-*; subst x.
    easy.
  }
  cbn - [ binomial "^" ].
  rewrite rngl_summation_summation_exch.
  rewrite Hps.
  apply rngl_summation_eq_compat.
  intros i Hi.
  specialize (newton_binomial (S m) 1 i) as H1.
  rewrite (Nat.add_1_l i) in H1.
  erewrite rngl_summation_eq_compat in H1; cycle 1. {
    intros j Hj.
    rewrite nat_pow_of_rngl_power.
    rewrite Nat.pow_1_l.
    now rewrite Nat.mul_1_r.
  }
  remember (S m) as x; cbn in H1; subst x.
  rewrite nat_pow_of_rngl_power.
  rewrite H1.
  rewrite rngl_summation_split_last; [ | easy ].
  rewrite (rngl_summation_shift 1); [ | flia ].
  rewrite Nat.sub_diag, Nat_sub_succ_1.
  rewrite binomial_diag, Nat.mul_1_l.
  rewrite Nat.add_sub.
  apply rngl_summation_eq_compat.
  intros j Hj.
  now rewrite Nat.add_comm, Nat.add_sub.
}
generalize Hpb; intros H1.
apply (f_equal (λ x, x mod p)) in H1.
rewrite <- Nat_mod_pow_mod in H1.
rewrite Nat.Div0.mod_same in H1.
rewrite Nat.pow_0_l in H1; [ | easy ].
symmetry in H1.
assert (Hsz : ∀ k, k < m → _S p k ≡ 0 mod p). {
  intros * Hk.
  progress unfold _S.
  destruct (Nat.eq_dec k 0) as [Hkz| Hkz]. {
    subst k; cbn.
    rewrite rngl_summation_const; [ | easy ].
    rewrite Nat.sub_0_r, Nat.mul_1_r.
    rewrite <- Nat.sub_succ_l; [ | flia Hmp ].
    rewrite Nat_sub_succ_1.
    clear.
    progress unfold rngl_of_nat.
    rewrite nat_rngl_mul_nat.
    rewrite Nat.mul_1_l.
    replace p with (0 + 1 * p) at 1 by now rewrite Nat.mul_1_l.
    apply Nat.Div0.mod_add.
  }
  apply IHm; [ easy | ].
  flia Hmp Hk Hkz.
}
rewrite rngl_summation_split_last in H1; [ | easy ].
rewrite <- Nat.Div0.add_mod_idemp_l in H1.
rewrite nat_summation_mod_idemp in H1.
rewrite Nat.Div0.add_mod_idemp_l in H1.
rewrite all_0_rngl_summation_0 in H1; cycle 1. {
  intros i Hi.
  rewrite <- Nat.Div0.mul_mod_idemp_r.
  rewrite Hsz; [ | flia Hi ].
  rewrite Nat.Div0.mod_0_l.
  rewrite Nat.mul_0_r.
  apply Nat.Div0.mod_0_l.
}
rewrite Nat.add_0_l in H1.
rewrite binomial_succ_diag_l in H1.
rewrite Nat.Div0.mod_0_l in H1.
apply (Nat.mul_cancel_l _ _ (inv_mod (S m) p)) in H1; cycle 1. {
  apply inv_mod_neq_0; [ easy | flia Hmp ].
}
rewrite Nat.mul_0_r in H1.
apply (f_equal (λ a, a mod p)) in H1.
rewrite Nat.Div0.mul_mod_idemp_r in H1.
rewrite Nat.mul_assoc in H1.
rewrite <- Nat.Div0.mul_mod_idemp_l in H1.
rewrite mul_inv_diag_l_mod in H1; [ | easy | ]; cycle 1. {
  split; [ now apply -> Nat.succ_le_mono | ].
  flia Hmp.
}
now rewrite Nat.mul_1_l in H1.
Qed.

(* to be completed
Theorem Fermat_two_squares_any :
  ∀ n,
  (∀ p k, (p, k) ∈ prime_decomp_with_power n → p mod 4 ≠ 3 ∨ Nat.Even k)
  ↔ ∃ a b, n = a² + b².
Proof.
intros.
split; intros Hn. {
  remember (resolve_2sq n) as lab eqn:Hlab.
  symmetry in Hlab.
  destruct lab as [| (a, b)]. {
    progress unfold resolve_2sq in Hlab.
    remember (n =? 0) as nz eqn:Hnz.
    symmetry in Hnz.
    destruct nz; [ easy | ].
    apply Nat.eqb_neq in Hnz.
    remember (n =? 1) as n1 eqn:Hn1.
    symmetry in Hn1.
    destruct n1; [ easy | ].
    apply Nat.eqb_neq in Hn1.
    remember (has_3_mod_4_at_odd_power _) as x eqn:Hx.
    symmetry in Hx.
    destruct x. {
      clear Hlab.
      apply existsb_exists in Hx.
      destruct Hx as (pk & Hpk & Hx).
      destruct pk as (p, k); cbn - [ "mod" ] in Hx.
      specialize (Hn _ _ Hpk).
      apply Bool.andb_true_iff in Hx.
      destruct Hx as (Hx, Hy).
      apply Nat.eqb_eq in Hx, Hy.
      destruct Hn as [Hn| Hn]; [ easy | ].
      destruct Hn as (m, Hm).
      subst k.
      cbn - [ "*" "mod" ] in Hy.
      now rewrite Nat.mul_comm, Nat.Div0.mod_mul in Hy.
    }
    clear Hx.
    apply solutions_nil_iff in Hlab.
    apply List.map_eq_nil in Hlab.
    progress unfold prime_decomp_with_power in Hlab.
    apply list_regroup_nil_iff in Hlab.
    apply prime_decomp_nil_iff in Hlab.
    now destruct Hlab.
  }
  exists a, b.
Search resolve_2sq.
Theorem resolve_2sq_spec :
  ∀ n a b, (a, b) ∈ resolve_2sq n → n = a² + b².
Proof.
intros * Hab.
progress unfold resolve_2sq in Hab.
remember (n =? 0) as nz eqn:Hnz; symmetry in Hnz.
destruct nz. {
  apply Nat.eqb_eq in Hnz; subst n.
  destruct Hab as [Hab| Hab]; [ | easy ].
  now injection Hab; clear Hab; intros; subst.
}
apply Nat.eqb_neq in Hnz.
remember (n =? 1) as n1 eqn:Hn1; symmetry in Hn1.
destruct n1. {
  apply Nat.eqb_eq in Hn1; subst n.
  destruct Hab as [Hab| Hab]; [ | easy ].
  now injection Hab; clear Hab; intros; subst.
}
apply Nat.eqb_neq in Hn1.
(* à décommenter quand je suis prêt
induction n as (n, IHn) using lt_wf_rec.
*)
remember (has_3_mod_4_at_odd_power _) as x eqn:Hx; symmetry in Hx.
destruct x; [ easy | ].
specialize (proj1 (List_existsb_not_exists _ _ _) Hx) as H1.
cbn - [ "mod" ] in H1; clear Hx.
remember (prime_decomp_with_power n) as pd eqn:Hpd; symmetry in Hpd.
destruct pd as [| (p, e)]; [ easy | ].
cbn in Hab.
remember (resolve_2sq_for_prime_4k_1_or_2_with_pow _) as x eqn:Hx.
symmetry in Hx.
destruct x as ((u, v), e1).
cbn in Hab.
(*
remember (Nat.odd e) as oe eqn:Hoe.
symmetry in Hoe.
destruct oe. {
  specialize (H1 (p, e) (or_introl eq_refl)).
  cbn - [ "mod" ] in H1.
  apply Bool.andb_false_iff in H1.
...
*)
Theorem resolve_2sq_for_prime_4k_1_or_2_with_pow_eq :
  ∀ p a b e e1,
  p mod 4 ≠ 3 ∨ Nat.Even e
  → resolve_2sq_for_prime_4k_1_or_2_with_pow (p, e) =
    {| sol_ab := (a, b); sol_pow := e1 |}
  → a² + b² = p ∧ e1 = e.
Proof.
intros * Hp43 Hab.
progress unfold resolve_2sq_for_prime_4k_1_or_2_with_pow in Hab.
cbn - [ "/" "mod" ] in Hab.
destruct Hp43 as [Hp43| He]. {
  apply Nat.eqb_neq in Hp43.
  rewrite Hp43 in Hab.
  injection Hab; clear Hab; intros H1 Hr; subst e1.
  split; [ | easy ].
  apply Nat.eqb_neq in Hp43.
Theorem resolve_2sq_for_prime_4k_1_or_2_loop_eq :
  ∀ p it a b,
  p ≤ it
  → p mod 4 ≠ 3
  → resolve_2sq_for_prime_4k_1_or_2_loop it p = (a, b)
  → a² + b² = p.
Proof.
intros * Hit Hp43 Hr.
revert p Hit Hp43 Hr.
induction it; intros. {
  apply Nat.le_0_r in Hit; subst p.
  cbn in Hr.
  now  injection Hr; clear Hr; intros; subst.
}
cbn - [ "/" "mod" ] in Hr.
remember (sqrt_opp_1_mod p) as i eqn:Hi.
remember (min i (p - i)) as j eqn:Hj.
move p before b; move i before p; move j before i.
progress unfold squ_div in Hr.
remember (j² / p + 1 =? 1) as jp eqn:Hjp.
symmetry in Hjp.
destruct jp. {
  injection Hr; clear Hr; intros; subst a b.
  apply Nat.eqb_eq in Hjp.
  replace 1² with 1 by easy.
Theorem sqrt_opp_1_mod_squ_squ_add_1_divide :
  ∀ p, prime p → p mod 4 = 1 → Nat.divide p ((sqrt_opp_1_mod p)² + 1).
Proof.
intros * Hp Hp4.
apply Nat.Lcm0.mod_divide.
rewrite <- Nat.Div0.add_mod_idemp_l.
progress unfold sqrt_opp_1_mod.
remember (primitive_root p) as r eqn:Hr.
rewrite Nat_pow_mod_pow_mod.
remember ((p - 1) / 4) as a eqn:Ha.
rewrite Nat.pow_2_r.
rewrite Nat.Div0.mul_mod_idemp_l.
rewrite Nat.Div0.mul_mod_idemp_r.
rewrite <- Nat.pow_2_r.
rewrite <- Nat.pow_mul_r.
subst a.
progress replace ((p - 1) / 4 * 2) with ((p - 1) / 2); cycle 1. {
  progress replace 1 with (1 mod 4) in Hp4 at 2; cycle 1. {
    apply Nat.mod_small.
    now apply -> Nat.succ_lt_mono.
  }
  apply Nat_eq_mod_sub_0 in Hp4; cycle 1. {
    apply (Nat.le_trans _ 2); [ now apply -> Nat.succ_le_mono | ].
    now apply prime_ge_2.
  }
  apply Nat.Lcm0.mod_divide in Hp4.
  destruct Hp4 as (m, Hm).
  rewrite Hm.
  rewrite Nat.div_mul; [ | easy ].
  progress replace 4 with (2 * 2) by easy.
  rewrite Nat.mul_assoc.
  now apply Nat.div_mul.
}
progress replace 0 with (0 mod p) at 4; cycle 1. {
  apply Nat.mod_small.
  apply (Nat.lt_trans _ 1); [ easy | ].
  now apply prime_ge_2.
}
rewrite Nat.Div0.add_mod_idemp_l.
apply (Nat_add_mod_cancel_r _ _ (p - 1)).
rewrite Nat.add_sub_assoc, Nat.add_0_l; cycle 1. {
  apply (Nat.le_trans _ 2); [ now apply -> Nat.succ_le_mono | ].
  now apply prime_ge_2.
}
rewrite Nat.add_shuffle0, Nat.add_sub.
rewrite <- (Nat.mul_1_l p) at 2.
rewrite Nat.Div0.mod_add.
specialize (Fermat_little p Hp r) as H1.
assert (H : 1 ≤ r < p). {
  rewrite Hr.
Theorem primitive_root_bounds : ∀ p, 1 ≤ primitive_root p < p.
Proof.
intros.
progress unfold primitive_root.
Theorem primitive_root_upper_bound : ∀ p, primitive_root p < p.
Proof.
intros.
progress unfold primitive_root.
Theorem primitive_root_loop_upper_bound :
  ∀ it p r, 2 ≤ p → primitive_root_loop it p r < p.
Proof.
intros * H2p.
revert p r H2p.
induction it; intros; cbn. {
  now apply (Nat.lt_le_trans _ 2).
}
remember (is_primitive_root p r) as pr eqn:Hpr.
symmetry in Hpr.
destruct pr; [ | now apply IHit ].
Theorem exists_primitive_root :
  ∀ p, prime p → ∃ r, is_primitive_root p r = true.
Proof.
intros * Hp.
remember (prime_decomp_with_power (p - 1)) as pd eqn:Hpd.
assert
  (H1 :
     ∀ qe, qe ∈ pd →
     let '(qi, ei) := qe in
     let m := (p - 1) / qi in
     ∃ x, x ≠ 0 ∧ x ^ m ≢ 1 mod p). {
  intros (qi, ei) Hqe.
  cbn.
  apply (not_forall_in_interv_imp_exist 1 (p - 1)). {
    intros.
    apply Decidable.dec_and. {
      now destruct n; [ right | left ].
    }
    remember (n ^ ((p - 1) / qi) mod p) as b eqn:Hb.
    symmetry in Hb.
    destruct (Nat.eq_dec b 1) as [Hb1| Hb1]. {
      move Hb1 at top; subst b.
      right; intros H.
      apply H; clear H; symmetry.
      apply Nat.mod_1_l.
      now apply prime_ge_2.
    }
    left; intros H.
    rewrite Nat.mod_1_l in H; [ easy | ].
    now apply prime_ge_2.
  } {
    apply Nat.le_add_le_sub_r.
    now apply prime_ge_2.
  }
  intros H1.
  remember ((p - 1) / qi) as a eqn:Ha.
  specialize (summation_power_eq_0_mod p Hp) as H2.
  assert (∀ m, 1 ≤ m < p - 1 → ∑ (x = 0, p - 1), x ^ m ≡ (p - 1) mod p). {
    intros m Hm.
    rewrite rngl_summation_split_first; [ | easy ].
    rewrite nat_pow_of_rngl_power at 1.
    rewrite Nat.pow_0_l; [ | flia Hm].
    rewrite Nat.add_0_l.
    rewrite nat_summation_mod_idemp.
    erewrite rngl_summation_eq_compat; cycle 1. {
      intros i Hi.
      specialize (H1 i Hi).
      apply Decidable.not_and in H1; [ | left; flia Hi ].
      destruct H1 as [H1| H1]; [ flia H1 Hi | ].
      apply Nat.eq_dne in H1.
...
  assert (∀ m, 1 ≤ m < p - 1 → False). {
    intros m Hm.
    specialize (H1 m).
    assert (H : 1 ≤ m ≤ p - 1) by flia Hm.
    specialize (H1 H); clear H.
    specialize (H2 m Hm).
    apply H1; clear H1.
    split; [ flia Hm | ].
    intros H1.
...
replace a with (b + (a - b)) in *; cycle 1. {
  rewrite Nat.add_sub_assoc; [ | easy ].
  rewrite Nat.add_comm.
  apply Nat.add_sub.
}
rewrite Nat.add_comm, Nat.add_sub.
remember (a - b) as d eqn:Hd.
clear a Hd.
rename d into a; move a after b.
clear Hba.
symmetry.
(**)
revert b.
induction a; intros; [ now rewrite Nat.sub_diag | ].
destruct a. {
  cbn.
Search (S _ mod _).
...
revert a.
induction b; intros. {
  rewrite Nat.add_0_r, Nat.Div0.mod_0_l.
  rewrite Nat.sub_0_r.
  now rewrite Nat.Div0.mod_mod.
}
(* ouais, chais pas *)
...
revert b.
induction a; intros; [ now rewrite Nat.sub_diag, Nat.Div0.mod_0_l | ].
...
rewrite <- Nat.Div0.add_mod_idemp_l.
... ...
rewrite Nat_sub_mod.
...
...
mul_add_distr_r_in_summation:
  ∀ (b e : nat) (f g h : nat → nat),
    ∑ (i = b, e), (f i + g i) * h i = ∑ (i = b, e), (f i * h i + g i * h i)
rngl_summation_add_distr:
  ∀ {T : Type} {ro : ring_like_op T},
    ring_like_prop T
    → ∀ (g h : nat → T) (b k : nat),
        ∑ (i = b, k), (g i + h i) = (∑ (i = b, k), g i + ∑ (i = b, k), h i)%L
  rewrite rngl_summation_sub_distr.
...
  assert (Hpz : 1 ≤ p). {
    destruct p; [ easy | now apply -> Nat.succ_le_mono ].
  }
  clear - Hpz.
  induction m. {
    rewrite Nat.pow_1_r.
    erewrite rngl_summation_eq_compat; cycle 1. {
      intros i Hi.
      do 2 rewrite rngl_pow_1_r.
      progress unfold rngl_sub.
      cbn - [ "-" ].
      rewrite Nat.sub_succ_l; [ | easy ].
      now rewrite Nat.sub_diag.
    }
    cbn.
    rewrite rngl_summation_const; [ | easy ].
    rewrite Nat.sub_0_r, Nat.mul_1_r.
    rewrite <- Nat.sub_succ_l; [ | easy ].
    rewrite Nat_sub_succ_1; symmetry.
    clear Hpz.
    induction p; [ easy | ].
    rewrite rngl_of_nat_succ.
    rewrite Nat.add_1_l.
    now f_equal.
  }
...
  rewrite rngl_summation_split_first; [ | flia Hpz ].
  rewrite (rngl_summation_shift 1); [ | ].
  rewrite rngl_summation_split_last; [ | flia Hpz ].
  rewrite (rngl_summation_shift 1); [ | ].
...
erewrite rngl_summation_eq_compat; cycle 1. {
  intros i Hi.
...
cbn.
specialize (rngl_mul_summation_distr_l eq_refl) as H1.
cbn in H1.
cbn.
rewrite <- H1.
Search (rngl_has_opp_or_psub nat).
...
intros.
remember (sqrt_opp_1_mod p) as i eqn:Hi.
...

Theorem primitive_root_loop_bounds :
  ∀ it p r, 2 ≤ p → p ≤ it → 1 ≤ primitive_root_loop it p r < p.
Proof.
intros * H2p Hit.
revert p r H2p Hit.
induction it; intros; cbn. {
  now apply Nat.le_0_r in Hit; subst p.
}
destruct p; [ easy | ].
remember (is_primitive_root (S p) r) as pr eqn:Hpr.
symmetry in Hpr.
destruct pr; cycle 1. {
  apply IHit; [ easy | ].
...
intros.
remember (sqrt_opp_1_mod p) as i eqn:Hi.
progress unfold sqrt_opp_1_mod in Hi.
rewrite Nat_pow_mod_pow_mod in Hi.
remember (primitive_root p) as r eqn:Hr.
...
Print primitive_root.
Print primitive_root_loop.
Print is_primitive_root.
Theorem primitive_root_is_primitive_root :
  ∀ p, is_primitive_root p (primitive_root p) = true.
Proof.
intros.
progress unfold primitive_root.
Theorem primitive_root_loop_is_primitive_root :
  ∀ it p g,
  p ≤ it
  → is_primitive_root p (primitive_root_loop it p g) = true.
Proof.
intros * Hit.
revert p g Hit.
induction it; intros; [ now apply Nat.le_0_r in Hit; subst | cbn ].
remember (is_primitive_root p g) as pr eqn:Hpr; symmetry in Hpr.
destruct pr; [ easy | ].
... ...
apply primitive_root_loop_is_primitive_root.
...
progress unfold is_primitive_root.
apply all_true_rngl_and_list_true_iff.
intros a Ha.
apply Bool.negb_true_iff.
apply Nat.eqb_neq.
intros H1.
remember (primitive_root p) as r eqn:Hr.
apply -> in_List_uniq_iff in Ha.
rename a into q.
rewrite Nat_pow_mod_pow_mod in H1.
Print primitive_root_loop.
... ...
... ...
  __admit.
}
specialize (H1 H); clear H.
progress replace (p - 1) with ((p - 1) / 2 * 2) in H1; cycle 1. {
  rewrite Nat.mul_comm.
  rewrite <- Nat.Lcm0.divide_div_mul_exact. {
    rewrite Nat.mul_comm.
    now apply Nat.div_mul.
  }
  progress replace 1 with (1 mod 4) in Hp4 at 2; cycle 1. {
    apply Nat.mod_small.
    now apply -> Nat.succ_lt_mono.
  }
  apply Nat_eq_mod_sub_0 in Hp4; cycle 1. {
    apply (Nat.le_trans _ 2); [ now apply -> Nat.succ_le_mono | ].
    now apply prime_ge_2.
  }
  apply Nat.Lcm0.mod_divide in Hp4.
  destruct Hp4 as (m, Hm).
  rewrite Hm.
  progress replace 4 with (2 * 2) by easy.
  rewrite Nat.mul_assoc.
  apply Nat.divide_factor_r.
}
rewrite Nat.pow_mul_r in H1.
remember (r ^ ((p - 1) / 2)) as a eqn:Ha.
progress replace 1 with (1 mod p) in H1 at 2; cycle 1. {
  apply Nat.mod_small.
  now apply prime_ge_2.
}
apply Nat_eq_mod_sub_0 in H1; cycle 1. {
  apply Nat.pow_lower_bound.
  rewrite Ha.
  apply Nat.pow_nonzero.
  ___admit.
}
rewrite Nat_squ_sub_1 in H1.
Search ((_ * _) ≡ 0 mod _).
...
rewrite Nat.pow_2_r in H1.
...
... ...
specialize (primitive_root_is_primitive_root p) as H1.
rewrite <- Hr in H1.
... ...
... ...
apply resolve_2sq_for_prime_4k_1_or_2_with_pow_eq in Hx.
...

Theorem Fermat_two_squares :
  ∀ p, prime p → p mod 4 = 1 → ∃! a b, (p = a² + b²).
...

Theorem prime_decomp_spec :
  ∀ n pd, n ≠ 0 →
  prime_decomp n = pd ↔ Sorted le pd ∧ Forall prime pd ∧ ∏ (p ∈ pd), p = n.
Proof.
intros * Hnz.
(*
assert (hhhhhhh : ∀ (p q : nat) pd, p ∈ pd → p ∈ q :: pd).
now intros; right.
Show Proof.
*)
split. {
  intros Hpd.
  rewrite <- Hpd.
  split; [ apply Sorted_prime_decomp | ].
  split. {
    apply Forall_forall.
    apply in_prime_decomp_is_prime.
  }
  now apply prime_decomp_prod_all.
}
intros (Hs & Hpd & Hp).
revert n Hnz Hp.
induction pd as [| p]; intros. {
  rewrite rngl_product_list_empty in Hp; [ | easy ].
  now subst n.
}
rewrite rngl_product_list_cons in Hp.
generalize Hs; intros H.
apply Sorted_inv in H.
destruct H as (H & _).
specialize (IHpd H); clear H.
generalize Hpd; intros H.
apply Forall_cons_iff in H.
destruct H as (_ & H).
specialize (IHpd H); clear H.
specialize (IHpd (∏ (p ∈  pd), p)).
assert (H : ∏ (p ∈ pd), p ≠ 0). {
  intros H.
  replace 0 with 0%L in H by easy.
  apply rngl_product_list_integral in H; [ | easy | easy | easy ].
  destruct H as (q & Hq & H); subst q.
  specialize (proj1 (Forall_forall prime (p :: pd)) Hpd) as H1.
  now specialize (H1 0%L (or_intror Hq)).
}
specialize (IHpd H eq_refl); clear H.
rewrite <- Hp.
clear n Hnz Hp.
remember (∏ (i ∈ _), _) as x in IHpd; subst x. (* renaming *)
rewrite <- IHpd at 2.
clear IHpd.
(**)
apply Sorted_inv in Hs.
destruct Hs as (Hs, Hr).
apply Forall_cons_iff in Hpd.
destruct Hpd as (Hp, Hpd).
Theorem glop :
  ∀ p pd,
  HdRel le p pd
  → prime p
  → Sorted le pd
  → Forall prime pd
  → prime_decomp (p * ∏ (i ∈ pd), i)%L = p :: prime_decomp (∏ (i ∈ pd), i).
Proof.
intros * Hr Hp Hs Hpd.
revert p Hr Hp.
induction pd as [| q]; intros. {
  rewrite rngl_product_list_empty; [ | easy ].
  rewrite Nat.mul_1_r.
  replace 1%L with 1 by easy; cbn.
  now apply prime_decomp_of_prime.
}
rewrite rngl_product_list_cons.
rewrite Nat.mul_assoc.
(* faudrait un théorème avec un "n" général, au lieu de "p". Ce "n"
   serait le produit de nombres premiers inférieurs à ceux de "pd" *)
...

Theorem prime_decomp_with_power_prod_all :
  ∀ n, n ≠ 0 → ∏ (pk ∈ prime_decomp_with_power n), fst pk ^ snd pk = n.
Proof.
intros * Hnz.
specialize (prime_decomp_prod_all n Hnz) as H1.
progress unfold prime_decomp_with_power.
remember (prime_decomp n) as pd eqn:Hp; symmetry in Hp.
revert n Hnz Hp H1.
induction pd as [| p]; intros; [ easy | ].
cbn.
rewrite fold_list_regroup.
remember (list_regroup Nat.eqb pd) as g eqn:Hg.
symmetry in Hg.
destruct g as [| (a, k)]. {
  apply list_regroup_nil_iff in Hg; subst pd.
  rewrite rngl_product_list_only_one in H1.
  rewrite rngl_product_list_only_one; cbn.
  now rewrite Nat.mul_1_r.
}
rewrite rngl_product_list_cons in H1.
specialize (IHpd (∏ (i ∈ pd), i)).
assert (H : ∏ (i ∈ pd), i ≠ 0). {
  clear - Hp.
  revert n Hp.
  induction pd as [| q]; intros. {
    now rewrite rngl_product_list_empty.
  }
  rewrite rngl_product_list_cons.
  apply Nat.neq_mul_0.
  split. {
    intros H; subst q.
    specialize (in_prime_decomp_is_prime n 0) as H1.
    rewrite Hp in H1.
    cbn in H1.
    progress unfold prime in H1.
    cbn in H1.
    apply Bool.diff_false_true.
    apply H1.
    now right; left.
  }
  apply (IHpd (p * ∏ (i ∈ pd), i)).
Search (prime_decomp (_ * _)).
About prime_decomp_mul.
...
  rewrite primt_decomp_mul
... ...
specialize (IHpd H); clear H.
...
remember (p =? a) as pa eqn:Hpa; symmetry in Hpa.
destruct pa. {
  apply Nat.eqb_eq in Hpa; subst a.
  rewrite rngl_product_list_cons.
  cbn - [ rngl_power ].
...

Theorem Fermat_two_squares_any :
  ∀ n,
  (∀ p k, (p, k) ∈ prime_decomp_with_power n → p mod 4 ≠ 3 ∨ Nat.Even k)
  ↔ ∃ a b, n = a² + b².
Proof.
intros.
split. {
  intros Hp.
  induction n as (n, IHn) using lt_wf_rec.
  remember (prime_decomp_with_power n) as pdp eqn:Hpdp.
  symmetry in Hpdp.
(*
  progress unfold prime_decomp_with_power in Hpdp.
  remember (prime_decomp n) as pd eqn:Hpd.
  symmetry in Hpd.
Print list_regroup.
...
*)
  revert n Hpdp IHn.
  induction pdp as [| (p, k)]; intros. {
    progress unfold prime_decomp_with_power in Hpdp.
    apply list_regroup_nil_iff in Hpdp.
    apply prime_decomp_nil_iff in Hpdp.
    destruct Hpdp; subst n; [ now exists 0, 0 | ].
    now exists 0, 1.
  }
  assert (H : ∀ p k, (p, k) ∈ pdp → p mod 4 ≠ 3 ∨ Nat.Even k). {
    now intros; apply Hp; right.
  }
  set (m := ∏ (pk ∈ pdp), fst pk ^ snd pk).
  specialize (IHpdp H m); clear H.
  assert (H : prime_decomp_with_power m = pdp). {
    progress unfold m.
    progress unfold prime_decomp_with_power.
Print list_expand.
Theorem glop : ∀ la n,
  prime_decomp_with_power n = la
  → list_regroup Nat.eqb (list_expand la) = la.
Proof.
intros * Hn.
revert n Hn.
induction la as [| (p, k)]; intros; [ easy | cbn ].
rewrite fold_list_expand.
rewrite fold_list_regroup.
Inspect 6.
Search prime_decomp_with_power.
...
specialize (IHla (prime_decomp_with_power n)).
...
Theorem glop : ∀ la n pk,
  prime_decomp_with_power n = pk :: la
  → list_regroup Nat.eqb (list_expand la) = la.
Proof.
intros * Hpd.
...
revert n pk Hpd.
induction la as [| (p, k)]; intros; [ easy | ].
cbn.
progress unfold list_expand in IHla.
Theorem list_regroup_app {A} (eq : A → _) :
  ∀ la lb,
  list_regroup eq (la ++ lb) =
    list_regroup eq (list_expand (list_regroup eq la ++ list_regroup eq lb)).
Proof.
intros.
progress unfold list_expand.
rewrite List.flat_map_app.
revert lb.
induction la as [| a]; intros; cbn. {
  do 2 rewrite fold_list_regroup.
  symmetry.
  remember (list_regroup eq lb) as lc eqn:Hlc.
  symmetry in Hlc.
  destruct lc as [| (p, k)]; [ easy | ].
  cbn.
  rewrite fold_list_regroup.
  rewrite fold_list_expand.
  rewrite <- Hlc.
  revert p k lc Hlc.
  induction lb as [| q]; intros; [ easy | cbn ].
  rewrite fold_list_regroup.
  cbn in Hlc.
  rewrite fold_list_regroup in Hlc.
  rewrite Hlc.
  rewrite IHlb. {
    remember (list_regroup eq lb) as lgb eqn:Hlgb.
    symmetry in Hlgb.
    destruct lgb as [| (b, k')]. {
      injection Hlc; clear Hlc; intros; subst q k lc.
(* ouah, fait chier *)
...
  revert p k lc Hlc.
  induction lb as [| p]; intros; [ easy | cbn ].
  cbn in Hlc.
  remember (list_regroup eq lb) as gb eqn:Hgb.
  symmetry in Hgb.
  destruct gb as [| (p', k')]. {
    now injection Hlc; clear Hlc; intros; subst p k lc.
  }
  remember (eq p p') as pp eqn:Hpp; symmetry in Hpp.
  destruct pp. {
    injection Hlc; clear Hlc; intros; subst lc p0 k.
...
    apply IHlb.
...
  specialize (IHlb 
  rewrite IHlb; [ easy | ].
...
... ...
rewrite <- (glop Nat.eqb).
f_equal.
...
Theorem glop {A} eq : ∀ (la : list A), list_expand (list_regroup eq la) = la.
...
Check prime_decomp_prod_all.
...
    specialize (prime_decomp_with_power_prod_all m) as H1.
...
Search prime_decomp.
Inspect 2.
Search list_regroup.
...
prime_decomp_prod_all: ∀ n : nat, n ≠ 0 → ∏ (p ∈ prime_decomp n), p = n
    rewrite prime_decomp_prod_all.
...

Theorem Fermat_two_squares :
  ∀ p, prime p → p mod 4 = 1 → ∃! a b, (p = a² + b²).

*)
