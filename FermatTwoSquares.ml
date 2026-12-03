value rec prime_decomp_aux cnt n d =
  if cnt = 0 then []
  else
    let c = cnt - 1 in
    match n mod d with
    | 0 → [d :: prime_decomp_aux c (n / d) d]
    | _ → prime_decomp_aux c n (d + 1)
    end
;

value prime_decomp n =
  match n with
  | 0 | 1 → []
  | _ → prime_decomp_aux n n 2
  end
;

value list_regroup (la : list _) =
  List.fold_right
    (fun a lb →
       match lb with
       | [(b, k) :: lb'] →
           if a = b then [(b, k + 1) :: lb'] else [(a, 1); (b, k) :: lb']
       | [] →
           [(a, 1)]
       end)
    la []
;

value prime_decomp_with_power n = list_regroup (prime_decomp n);

value rec all_exp sol1 e r rev_rl =
  match e with
  | 0 | 1 → [r :: rev_rl]
  | _ →
      let e' = e - 1 in
      all_exp sol1 e' r [(sol1, e-1) :: rev_rl]
  end
;

value rec resolve_2sq_loop it (n : int) =
  match it with
  | 0 → [(31, 1)]
  | _ →
      let it' = it - 1 in
      let pd = prime_decomp_with_power n in
      if List.exists (fun pk → fst pk mod 4 = 3 && snd pk mod 2 = 1) pd then
        []
      else
        let rl =
          List.fold_left
            (fun rev_rl pk →
               let (p, e) = pk in
               if p mod 4 = 3 && e mod 2 = 0 then
                 [((p, 0), e / 2) :: rev_rl]
               else
                 match resolve_2sq_loop_for_prime it' p with
                 | Some sol → [(sol, e) :: rev_rl]
                 | None → []
                 end)
            [] pd
        in
        let rev_rl =
          List.fold_left
            (fun rev_rl r →
                let (sol1, e) = r in
                all_exp sol1 e r rev_rl)
            [] rl
        in
List.map fst rev_rl
end
(*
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
*)
and resolve_2sq_loop_for_prime it p =
  None
;
(*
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

(*
value resolve_2sq n =
  if n = 1 then [(1, 0)] else resolve_2sq_loop (3 * n) n
;
*)
