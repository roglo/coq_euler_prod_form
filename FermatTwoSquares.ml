(* Find the two squares of Fermat two squares' theorem
   Code stolen from the Rocq version and rewritten in OCaml
   in order to try to ameliorate and simplify it. *)

value bsort le la = List.sort (fun a b → if le a b then -1 else 1) la;

(* to be tested: primitive_root_mod 52784375983109; *)
(* tester ./fermat_2sq.out 943824928297829828 : ne marche pas
   alors qu'avec mon resolve_2sq de répertoire factor, ça marche
   et ça donne, même :
     943824928297829828=956627698²+169376432²
  ah oui, si on regarde le quart de 943824928297829828
  on tombe sur un nombre "probablement premier" que cette version-ci
  ne teste pas
  $ ./resolve_2sq 235956232074457457
  235956232074457457=478313849²+84688216²
  mais, sur notre répertoire :
  $ ./fermat_2sq.out 235956232074457457
  ne répond rien.
  Sous le toplevel, j'obtiens :
  # sqrt_opp_1_mod 235956232074457457;
  - : int = 219661298626971628
  Ça semble bon parce que son carré plus 1 est divisible par
  235956232074457457. Vérifié dans "factor". C'est marrant, parce
  que le mieux est d'utiliser le crible quadratique :
  $ ./factor -qs '219661298626971628*219661298626971628+1'
  48251086114487607624399710316970385:
    {5 17} 2405784461170333* 235956232074457457*
  Et t'as vu ? On retrouve que c'est bien un multiple du nombre, mais
  un chié multiple puisque c'est 5x17x un gros nombre premier.

  Donc, jusque là, c'est bon. Cependant mon mul_add_div ne fonctionne pas :
  # value p = 235956232074457457;
  value p : int = 235956232074457457
  # value i = sqrt_opp_1_mod p;
  value i : int = 219661298626971628
  # mul_add_div i i 1 p;
  - : int = 204491679199478272

  Ça devrait être 5x17x2405784461170333. Mais celui-ci vaut :
  $ ./factor '5*17*2405784461170333'
  204491679199478305: 5 17 2405784461170333*

  204491679199478272 vs
  204491679199478305

  Proche mais faux, probablement à cause du calcul flottant.
  Donc mul_add_div à revoir...
 *)

value sqrt_max_int = int_of_float (sqrt (float max_int));

value rec nat_mul_mod_loop a b c =
  if a = 0 || b = 0 then 0
  else if a = 1 then b mod c
  else if b = 1 then a mod c
  else if b mod 2 = 0 then nat_mul_mod_loop (a * 2 mod c) (b / 2) c
  else (nat_mul_mod_loop (a * 2 mod c) (b / 2) c + a) mod c
;

(* a * b mod c *)
value nat_mul_mod a b c =
  if a < sqrt_max_int && b < sqrt_max_int then a * b mod c
  else nat_mul_mod_loop a b c
;

value mul_add_div a b c d = (a * b + c) / d;

(* (a * b + c) / d *)
value mul_add_div a b c d =
  int_of_float ((float a *. float b +. float c) /. float d +. 0.5)
;

(* (a * b + 1) / c *)
(*
value mul_add_1_div a b c =
  int_of_float ((float a *. float b +. 1.) /. float c +. 0.5)
;
*)
(* sachant qu'on l'appelle avec un a * b + 1 divisible par c, ça
   donne a * b / c + 1 *)

(* a² / b *)
(* knowing that it is called with:
   - a < b
   - a²+1 divisible by b *)
value squ_div a b =
  if a < sqrt_max_int then a * a / b
  else failwith "squ_div_loop not yet implemented"
;

value nat_in_radix r a =
  if r < 2 then invalid_arg "nat_to_radix"
  else
    loop [] a where rec loop l a =
      if a = 0 then l
      else loop [a mod r :: l] (a / r)
;

value mul_in_radix r a b =
  let la = List.rev (nat_in_radix r a) in
  let lb = List.rev (nat_in_radix r b) in
  let rev_lc =
    loop 0 0 where rec loop carry i =
      if i ≥ List.length la + List.length lb then
        if carry = 0 then [] else [carry]
      else
        let acc =
          loop2 carry 0 where rec loop2 acc j =
            if j > i then acc
            else
              match List.nth_opt la j with
              | Some x →
                  match List.nth_opt lb (i - j) with
                  | Some y → loop2 (acc + x * y) (j + 1)
                  | None → loop2 acc (j + 1)
                  end
              | None →
                  match List.nth_opt lb (i - j) with
                  | Some y → loop2 acc (j + 1)
                  | None → failwith "fail"
                  end
              end

        in
        [acc mod r :: loop (acc / r) (i + 1)]
  in
  match List.rev rev_lc with
  | [0 :: l] → l
  | l → l
  end
;
(* mul_in_radix 10 10 10 *)

value mul2 r a b =
  if r < 1 then invalid_arg "mul2: bad radix"
  else if a < 0 then invalid_arg "mul2: negative 1st factor"
  else if b < 0 then invalid_arg "mul2: negative 2nd factor"
  else
    let a1 = a mod r in
    let a2 = a / r in
    let b1 = b mod r in
    let b2 = b / r in
    (* a = a2 * r + a1
       b = b2 * r + b1
       a * b = (a2 * b2) * r² + (a2 * b1 + a1 * b2) * r + a1 * b1) *)
    let d1 = a1 * b1 in
    let c1 = d1 mod r in
    let d2 = a2 * b1 + a1 * b2 + d1 / r in
    let c2 = d2 mod r in
    let d3 = a2 * b2 + d2 / r in
    let c3 = d3 mod r in
    let c4 = d3 / r in
    (c4, c3, c2, c1)
;

(* (a * b + c) / d *)
(*
(* to be called with a < d, b < d, c < d
   and (a * b + c) divisible by d *)
value rec mul_add_1_div a b c d =
  if a = 0 || b = 0 then 0
  else if a = 1 then (b + c) / d
  else if b = 1 then (a + c) / d
  else if b mod 2 = 0 then
    let a' = a * 2 in
    let b' = b / 2 in
    (* (a * b + c) / d =
       (a * 2 * b' + c) / d =
       (a' * b' + c) / d *)
    if a' < d then mul_add_1_div a' b' c d
    else
      (* (a * b + c) / d =
         (a' * b' + c) / d =
         ((d + (a' - d)) * b' + c) / d =
         (d * b' + (a' - d) * b' + c) / d =
         b' + ((a' - d) * b' + c) / d *)
      b' + mul_add_1_div (a' - d) b' c d
  else if a mod 2 = 0 then
    let a' = a / 2 in
    let b' = b' * 2 in
    if b' < d then mul_add_1_div a' b' c d
    else a' + mul_add_1_div a' (b' - d) c d
  else
    let a' = (a - 1) / 2 in
    let b' = (b - 1) / 2 in
    (* (a * b + c) / d =
       ((2 * a' + 1) * (2 * b' + 1) + c) / d =
       (4 * a' * b' + 2 * (a' + b') + c + 1) / d =
       (2 * (2 * a' * b' + a' + b') + c + 1) / d *)
... bon, je le sens pas, ce truc
*)

value rec nat_pow_mod a b c =
  match b with
  | 0 → 1
  | _ →
      let aac = nat_mul_mod a a c in
      if b mod 2 = 0 then
        nat_pow_mod aac (b / 2) c
      else
        let aac2 = nat_pow_mod aac (b / 2) c in
        nat_mul_mod a aac2 c
  end
;

value rec prime_decomp_aux cnt n d =
  if cnt = 0 then []
  else
    let c = cnt - 1 in
    if n / d < d then [n]
    else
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

value list_uniq eq la =
  List.fold_right
    (fun a lb →
       match lb with
       | [b :: lb'] → if eq a b then [b :: lb'] else [a; b :: lb']
       | [] → [a]
       end)
    la []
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

value is_primitive_root_mod p g =
  List.for_all (fun q → nat_pow_mod g ((p - 1) / q) p <> 1)
    (list_uniq (fun x y → x = y) (prime_decomp (p - 1)))
;

value rec primitive_root_mod_loop it p g =
  match it with
  | 0 → 0
  | _ →
      let it' = it - 1 in
      if is_primitive_root_mod p g then g
      else primitive_root_mod_loop it' p (g + 1)
  end
;

value primitive_root_mod p =
  primitive_root_mod_loop p p 2
;

value sqrt_opp_1_mod p =
  let g = primitive_root_mod p in
  nat_pow_mod g ((p - 1) / 4) p
;

value nat_diff a b = if a < b then b - a else a - b;

value sort_pair (a, b) = if a ≤ b then (b, a) else (a, b);

value compare_sol s1 s2 = fst s2 ≤ fst s1;

value diophante pab pcd =
  let (a, b) = pab in
  let (c, d) = pcd in
  (* (a²+b²)(c²+d²) = (ad+bc)²+(ac-bd)² = (ad-bc)²+(ac+bd)² *)
  let ac = a * c in
  let ad = a * d in
  let bc = b * c in
  let bd = b * d in
  let x1 = ad + bc in
  let y1 = nat_diff ac bd in
  let x2 = nat_diff ad bc in
  let y2 = ac + bd in
  (sort_pair (x1, y1), sort_pair (x2, y2))
;

value rec resolve_2sq_from_list i m xyl =
  match xyl with
  | [(x, y) :: xyl'] →
      if (x + i * y) mod m = 0 then
        (* p=((y-ix)/m)²+((x+iy)/m)² *)
        let a = nat_diff y (i * x) / m in
        let b = (x + i * y) / m in
        Some (a, b)
      else if (y + i * x) mod m = 0 then
        (* p=((y+ix)/m)²+((x-iy)/m)² *)
        let a = (y + i * x) / m in
        let b = nat_diff x (i * y) / m in
        Some (a, b)
      else resolve_2sq_from_list i m xyl'
  | [] → None
  end.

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
  | 0 → []
  | _ →
      let it' = it - 1 in
      let pd = prime_decomp_with_power n in
      if List.exists (fun (p, k) → p mod 4 = 3 && k mod 2 = 1) pd then
        []
      else
        let rl =
          List.fold_left
            (fun rev_rl (p, e) →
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
        List.fold_left
          (fun sol_list r →
             let (sol1, e) = r in
             match sol_list with
             | [] → [sort_pair sol1]
             | _ →
                 let sl =
                   List.fold_left
                     (fun sl sol2 →
                        let (sol1, sol2) = diophante sol1 sol2 in
                        [sort_pair sol1; sort_pair sol2 :: sl])
                     [] sol_list
                 in
                 list_uniq (fun s1 s2 → fst s1 = fst s2)
                   (bsort compare_sol sl)
             end)
          [] (List.rev rev_rl)
  end
and resolve_2sq_loop_for_prime it p =
  match it with
  | 0 → None
  | _ →
      let it' = it - 1 in
      if p = 2 then Some (1, 1)
      else if p mod 4 = 3 then None
      else
        let i = sqrt_opp_1_mod p in
        (* i²+1 ≡ 0 (mod p) *)
        (* i²+1 = m * p *)
        let m = squ_div i p + 1 in
        if m = 1 then Some (i, 1)
        else
          let xyl = resolve_2sq_loop it' m in
          resolve_2sq_from_list i m xyl
  end
;

value resolve_2sq n =
  if n = 1 then [(1, 0)] else resolve_2sq_loop n n
;

value resolve_and_print n =
  match resolve_2sq n with
  | [] → ()
  | sl → do {
      Printf.printf "%d" n;
      List.iter (fun (a, b) → Printf.printf "=%d²+%d²" a b) sl;
      Printf.printf "\n%!";
    }
  end
;

value arg_number = ref None;
value set_arg_number s = arg_number.val := Some s;
value from = ref False;

value speclist =
  Arg.align
    [("-f", Arg.Set from, " List all numbers from that number on");
     ("-", Arg.String set_arg_number, "")]
;
value usage =
  Printf.sprintf "usage: %s [options] - [Number]\n  \
   If no Number, list all Numbers starting from 1\n  Options:"
    Sys.argv.(0);

value main () = do {
  Arg.parse speclist set_arg_number usage;
  let n =
    match arg_number.val with
    | Some n → int_of_string n
    | None → 1
    end
  in
  if from.val || arg_number.val = None then
    loop n where rec loop n = do {
      resolve_and_print n;
      loop (n + 1)
    }
  else
    resolve_and_print n;
};

if Sys.interactive.val then () else main ();
