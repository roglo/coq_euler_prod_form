Set Nested Proofs Allowed.
From Stdlib Require Import Utf8 Arith(* Init.Nat*) SetoidList.
Import List.ListNotations.

Require Import RingLike.Core.
Require Import RingLike.IterMul.
Require Import RingLike.IterAnd.
Require Import RingLike.Nat_algebra.

Require Import Misc Primes.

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

Definition List_uniq {A} (eq : A → A → bool) (la : list A) :=
  List.fold_right
    (λ a lb,
       match lb with
       | b :: lb' => if eq a b then b :: lb' else a :: b :: lb'
       | [] => [a]
       end)
    [] la.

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

Definition is_primitive_root_mod p g :=
  ⋀ (q ∈ List_uniq Nat.eqb (prime_decomp (p - 1))),
    negb (Nat_pow_mod g ((p - 1) / q) p =? 1).

Definition two_squ_resolvable pd :=
  ⋀ (pk ∈ pd),
    let '(p, k) := pk in
    negb (Nat.eqb (p mod 4) 3) || Nat.even k.

Fixpoint primitive_root_mod_loop it p g :=
  match it with
  | 0 => 0
  | S it' =>
      if is_primitive_root_mod p g then g
      else primitive_root_mod_loop it' p (S g)
  end.

Definition primitive_root_mod p := primitive_root_mod_loop p p 2.

(*
Compute (
  List.map (λ n, (n, primitive_root_mod n))
    (List.filter is_prime (List.seq 1 100))).
*)

Definition sqrt_opp_1_mod p :=
  let g := primitive_root_mod p in
  Nat_pow_mod g ((p - 1) / 4) p.

(*
Compute (
  List.map (λ n, let i := sqrt_opp_1_mod n in (n, i, Nat_pow_mod i 2 n))
    (List.filter (λ n, (is_prime n && (n mod 4 =? 1))%bool) (List.seq 1 100))).
*)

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

(*
Fixpoint resolve_2sq_from_list i m xyl :=
  match xyl with
  | (x, y) :: xyl' =>
      if (x + i * y) mod m =? 0 then
        (* p=((y-ix)/m)²+((x+iy)/m)² *)
        let a := Nat_diff y (i * x) / m in
        let b := (x + i * y) / m in
        Some (a, b)
      else if (y + i * x) mod m =? 0 then
        (* p=((y+ix)/m)²+((x-iy)/m)² *)
        let a := (y + i * x) / m in
        let b := Nat_diff x (i * y) / m in
        Some (a, b)
      else resolve_2sq_from_list i m xyl'
  | [] => None
  end.
*)

Record sol := { sol_ab : (nat * nat); sol_pow : nat }.

Fixpoint all_exp sol1 e rev_rl :=
  match e with
  | 0 | 1 => rev_rl
  | S e' => all_exp sol1 e' ({| sol_ab := sol1; sol_pow := e-1 |} :: rev_rl)
  end.

(*
Fixpoint resolve_2sq_loop it (n : nat) :=
  match it with
  | 0 => []
  | S it' =>
      let pd := prime_decomp_with_power n in
      if List.existsb
           (λ pk, ((fst pk mod 4 =? 3) && Nat.odd (snd pk))%bool) pd
      then
        []
      else
        let rl :=
          List.fold_left
            (λ rev_rl pk,
               let '(p, e) := pk in
               if ((p mod 4 =? 3) && Nat.even e)%bool then
                 ((p, 0), e / 2) :: rev_rl
               else
                 match resolve_2sq_loop_for_prime it' p with
                 | Some sol => (sol, e) :: rev_rl
                 | None => []
                 end)
            pd []
        in
        let rev_rl :=
          List.fold_left
            (λ rev_rl r,
                let '(sol1, e) := r in
                all_exp sol1 e r rev_rl)
            rl []
        in
        List.fold_left
          (λ sol_list r,
             let '(sol1, e) := r in
             match sol_list with
             | [] => [sort_pair Nat.leb sol1]
             | _ =>
                 let sl :=
                   List.fold_left
                     (λ sl sol2,
                        let '(sol1, sol2) := diophante sol1 sol2 in
                        sort_pair Nat.leb sol1 :: sort_pair Nat.leb sol2 :: sl)
                     sol_list []
                 in
                 List_uniq (λ s1 s2, fst s1 =? fst s2)
                   (bsort compare_sol sl)
             end)
          (List.rev rev_rl) []
  end
with resolve_2sq_loop_for_prime it p :=
  if p =? 2 then Some (1, 1)
  else if p mod 4 =? 3 then None
  else
    match it with
    | 0 => None
    | S it' =>
        let i := sqrt_opp_1_mod p in
        (* i²+1 ≡ 0 (mod p) *)
        (* i²+1 = m * p *)
        let m := (i² + 1) / p in
        if m =? 1 then Some (i, 1)
        else
          let xyl := resolve_2sq_loop it' m in
          resolve_2sq_from_list i m xyl
    end.
*)

(* a² / b *)
Definition squ_div a b := a² / b.

Definition solutions rl :=
  let rev_rl :=
    List.fold_left
      (λ rev_rl r,
         let sol1 := sol_ab r in
         let e := sol_pow r in
         all_exp sol1 e (r :: rev_rl))
      rl []
  in
  List.fold_left
    (λ sol_list r,
       let sol1 := sol_ab r in
       let e := sol_pow r in
       match sol_list with
       | [] => [sort_pair Nat.leb sol1]
       | _ =>
           let sl :=
             List.fold_left
               (λ sl sol2,
                  let (sol1, sol2) := diophante sol1 sol2 in
                  sort_pair Nat.leb sol1 :: sort_pair Nat.leb sol2 :: sl)
               sol_list []
           in
           List_uniq (λ s1 s2, fst s1 =? fst s2)
             (bsort compare_sol sl)
       end)
    (List.rev rev_rl) [].

Fixpoint resolve_2sq_for_prime_4k_1_or_2_loop it p :=
  match it with
  | 0 => (0, 0)
  | S it' =>
      let i := sqrt_opp_1_mod p in
      (* i²+1 ≡ 0 (mod p) *)
      (* i²+1 = m * p *)
      let i := min i (p - i) in
      let m := squ_div i p + 1 in
      if m =? 1 then (i, 1)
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
        resolve_2sq_from_list i m xyl
  end.

Definition resolve_2sq_for_prime_4k_1_or_2 p :=
  resolve_2sq_for_prime_4k_1_or_2_loop p p.

Definition resolve_2sq n :=
  if n =? 0 then [(0, 0)]
  else if n =? 1 then [(1, 0)]
  else
    let pd := prime_decomp_with_power n in
    if List.existsb
         (λ pk, ((fst pk mod 4 =? 3) && (snd pk mod 2 =? 1))%bool) pd
    then
      []
    else
      let rl :=
        List.map
          (λ pe,
             let p := fst pe in
             let e := snd pe in
             if p mod 4 =? 3 then {| sol_ab := (p, 0); sol_pow := e / 2 |}
             else
               {| sol_ab :=
                   resolve_2sq_for_prime_4k_1_or_2 p; sol_pow := e |})
          pd
      in
      solutions rl.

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
  destruct lab as [| ab]. {
    progress unfold resolve_2sq in Hlab.
    remember (n =? 0) as nz eqn:Hnz.
    symmetry in Hnz.
    destruct nz; [ easy | ].
    apply Nat.eqb_neq in Hnz.
    remember (n =? 1) as n1 eqn:Hn1.
    symmetry in Hn1.
    destruct n1; [ easy | ].
    apply Nat.eqb_neq in Hn1.
    remember (existsb _ _) as x eqn:Hx.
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
      now rewrite Nat.mul_comm, Nat.Div0.mod_mul in Hy.
    }
    clear Hx.
...
    progress unfold solutions in Hlab.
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
