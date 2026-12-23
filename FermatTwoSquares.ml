(* Find the two squares of Fermat two squares' theorem
   Code stolen from the Rocq version and rewritten in OCaml
   in order to try to ameliorate and simplify it. *)

value bsort le la = List.sort (fun a b → if le a b then -1 else 1) la;

value rec string_of_list_sep soe s sep =
  fun
  | [] → s
  | [a] → s ^ soe a
  | [a :: l] → s ^ soe a ^ string_of_list_sep soe sep sep l
  end
;
value string_of_list string_of_elem l =
  "[" ^ string_of_list_sep string_of_elem "" "; " l ^ "]"
;

value string_of_list_int = string_of_list string_of_int;

module BigNum =
  struct
    type t = {num : list int};
    value radix = ref 10;
    value set_radix r =
      if r < 0 then invalid_arg "BigNum.set_radix: radix must be positive"
      else if r < 2 then invalid_arg "BigNum.set_radix: radix must be >= 2"
      else radix.val := r
    ;
    value of_int' r a =
      loop [] a where rec loop l a =
        if a = 0 then l
        else loop [a mod r :: l] (a / r)
    ;
    value of_int a = {num = of_int' radix.val a};
    value to_int' r la = List.fold_left (fun acc a → acc * r + a) 0 la;
    value to_int la = to_int' radix.val la.num;
    value rec add_loop carry la lb =
      match (la, lb) with
      | ([a :: la'], [b :: lb']) →
          let c = a + b + carry in
          [c mod radix.val :: add_loop (c / radix.val) la' lb']
      | ([a :: la'], []) →
          let c = a + carry in
          [c mod radix.val :: add_loop (c / radix.val) la' []]
      | ([], [b :: lb']) →
          let c = b + carry in
          [c mod radix.val :: add_loop (c / radix.val) [] lb']
      | ([], []) →
          if carry = 0 then [] else [carry]
      end
    ;
    value add la lb =
      {num = List.rev (add_loop 0 (List.rev la.num) (List.rev lb.num))}
    ;
    value opp la = {num = List.map (fun a → -a) la.num};
    value sub la lb = add la (opp lb);
    value rec convol_prod la lb i acc j =
      if j > i then acc
      else
        match List.nth_opt la j with
        | Some x →
            match List.nth_opt lb (i - j) with
            | Some y → convol_prod la lb i (acc + x * y) (j + 1)
            | None → convol_prod la lb i acc (j + 1)
            end
        | None →
            match List.nth_opt lb (i - j) with
            | Some y → convol_prod la lb i acc (j + 1)
            | None → failwith "fail"
            end
        end
    ;
    value mul' r la lb =
      let la = List.rev la in
      let lb = List.rev lb in
      let len = List.length la + List.length lb in
      let rev_lc =
        loop 0 0 where rec loop carry i =
          if i ≥ len then
            if carry = 0 then [] else [carry]
          else
            let acc = convol_prod la lb i carry 0 in
            [acc mod r :: loop (acc / r) (i + 1)]
      in
      {num =
         match List.rev rev_lc with
         | [0 :: l] → l
         | l → l
         end}
    ;
    value mul la lb = mul' radix.val la.num lb.num;
    value mul_nat r a b = mul' r (of_int' r a) (of_int' r b);
    value rec modulo' r la b =
      match la with
      | [a :: la1] →
          match la1 with
          | [a2 :: la2] →
              let a' = (int_mul_mod a r b + a2) mod b in
              modulo' r [a' :: la2] b
          | [] →
              of_int' r a
          end
        | [] → []
      end
    and int_mul_mod a b c =
      if b = 0 then 0
      else if a < max_int / b then a * b mod c
      else to_int' 2 (modulo' 2 (mul_nat 2 a b).num c)
    ;
    value modulo la b =
      let r = min b radix.val in
      {num = modulo' radix.val (List.map (fun a → a mod r) la.num) b}
    ;
    value rec quotient' la b =
      match la with
      | [a :: la1] →
          if a < b then
            match la1 with
            | [a2 :: la2] →
                if a >= max_int / radix.val then
                  failwith
                    (Printf.sprintf
                       "BigNum.quotient, too big mul: %d * %d" a radix.val)
                else
                  let a' = a * radix.val + a2 in
                  quotient' [a' :: la2] b
            | [] →
                []
            end
          else
            match la1 with
            | [a2 :: la2] →
                let a' = a mod b * radix.val + a2 in
                let q = quotient' [a' :: la2] b in
                let q =
                  List.init (1 + List.length la2 - List.length q)
                    (fun _ → 0) @ q
                in
                [a / b :: q]
            | [] →
                of_int' radix.val (a / b)
            end
        | [] → []
      end
    ;
    value quotient la b = {num = quotient' la.num b};
    value with_radix r f = do {
      let old_r = radix.val in
      set_radix r;
      let u = try f () with e → do { radix.val := old_r; raise e } in
      radix.val := old_r; u
    };
    value \+ = add;
    value \- = sub;
    value \* = mul;
    value \/ la b = quotient la b;
    value \mod la b = modulo la b;
  end;

(* BigNum.(of_int 239 * of_int 4649 + of_int 18) *)

value max_radix = int_of_float (sqrt (float max_int));
BigNum.(set_radix max_radix);

(* a * b mod c *)
value nat_mul_mod a b c =
  BigNum.(to_int ((of_int a * of_int b) mod c))
;

(* a² / b *)
value squ_div a b =
  BigNum.(
    with_radix 2
      (fun _ →
         let n = BigNum.of_int a in
         to_int (n * n / b)))
;

(* a ^ b mod c *)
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
    let q = n / d in
    if q < d then [n]
    else
      match n mod d with
      | 0 → [d :: prime_decomp_aux c q d]
      | _ →
          prime_decomp_aux c n
            (if d = 2 then 3
             else if d = 3 then 5
             else if d mod 6 = 1 then d + 4 else d + 2)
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

value primitive_root_mod p = primitive_root_mod_loop p p 2;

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

(* mul_sub_div i x y m = |ix-y|/m *)
value mul_sub_div i x y m =
  BigNum.(
    with_radix 2 (fun _ → to_int ((of_int i * of_int x - of_int y) / m)))
;

(* mul_add_div i x y m = (ix+y)/m *)
value mul_add_div i x y m =
  BigNum.(
    with_radix 2 (fun _ → to_int ((of_int i * of_int x + of_int y) / m)))
;

value rec resolve_2sq_from_list p i m xyl =
  match xyl with
  | [(x, y) :: xyl'] →
      if (x + BigNum.int_mul_mod i y m) mod m = 0 then
        (* p=((y-ix)/m)²+((x+iy)/m)² *)
        let a = mul_sub_div i x y m in
        let b = mul_add_div i y x m in
        (a, b)
      else if (y + BigNum.int_mul_mod i x m) mod m = 0 then
        (* p=((y+ix)/m)²+((x-iy)/m)² *)
        let a = mul_add_div i x y m in
        let b = mul_sub_div i y x m in
        (a, b)
      else
        resolve_2sq_from_list p i m xyl'
  | [] →
      failwith "resolve_2sq_from_list"
  end.

type sol = { sol_ab : (int * int); sol_pow : int };

value rec all_exp sol1 e rev_rl =
  match e with
  | 0 | 1 → rev_rl
  | _ →
      let e' = e - 1 in
      all_exp sol1 e' [{sol_ab = sol1; sol_pow = e-1} :: rev_rl]
  end
;

value solutions n rl =
(**)
let _ = Printf.eprintf "solutions %d: %s\n%!" n (string_of_list (fun r → Printf.sprintf "{sol_ab = (%d,%d); sol_pow = %d}" (fst r.sol_ab) (snd r.sol_ab) r.sol_pow) rl) in
(**)
(**)
  let rev_rl =
    List.fold_left
      (fun rev_rl r →
          let {sol_ab = sol1; sol_pow = e} = r in
          all_exp sol1 e [r :: rev_rl])
      [] rl
  in
(*
let rev_rl = List.rev rl in
*)
  List.fold_left
    (fun sol_list r →
       let {sol_ab = sol1; sol_pow = e} = r in
       match sol_list with
       | [] → [sort_pair sol1]
       | _ →
           let sl =
             List.fold_left
               (fun sl sol2 →
(**)
let _ = Printf.eprintf "diophante (%d,%d) (%d,%d)" (fst sol1) (snd sol1) (fst sol2) (snd sol2) in
(**)
                  let (sol1, sol2) = diophante sol1 sol2 in
(**)
let _ = Printf.eprintf " = (%d,%d) (%d,%d)\n%!" (fst sol1) (snd sol1) (fst sol2) (snd sol2) in
(**)
                  [sort_pair sol1; sort_pair sol2 :: sl])
               [] sol_list
           in
(**)
let _ = Printf.eprintf "all diophantes: %s\n%!" (string_of_list (fun (x, y) → Printf.sprintf "(%d,%d)" x y) sl) in
(**)
let r =
           list_uniq (fun s1 s2 → fst s1 = fst s2)
             (bsort compare_sol sl)
in
(**)
let _ = Printf.eprintf "all diophantes: %s\n%!" (string_of_list (fun (x, y) → Printf.sprintf "(%d,%d)" x y) r) in
(**)
r
       end)
    [] (List.rev rev_rl)
;

value rec resolve_2sq_for_prime_4k_1_or_2 p =
  let i = sqrt_opp_1_mod p in
  (* i²+1 ≡ 0 (mod p) *)
  (* i²+1 = m * p *)
  let i = min i (p - i) in
  let m = squ_div i p + 1 in
  if m = 1 then (i, 1)
  else
    let pd = prime_decomp_with_power m in
    let rl =
      List.map
        (fun (p, e) →
           {sol_ab = resolve_2sq_for_prime_4k_1_or_2 p; sol_pow = e}) pd
    in
    let xyl = solutions m rl in
(**)
let _ = Printf.eprintf "resolve_2sq_from_list %d: %s\n%!" p (string_of_list (fun r → Printf.sprintf "(%d,%d)" (fst r) (snd r)) xyl) in
(**)
    resolve_2sq_from_list p i m xyl
;

value resolve_2sq n =
  if n = 1 then [(1, 0)]
  else
    let pd = prime_decomp_with_power n in
(**)
let _ = Printf.eprintf "%d=%s\n%!" n (string_of_list_sep (fun (p, e) → string_of_int p ^ if e = 1 then "" else if e = 2 then "²" else if e = 3 then "³" else "^" ^ string_of_int e) "" "*" pd) in
(**)
    if List.exists (fun (p, k) → p mod 4 = 3 && k mod 2 = 1) pd then
      []
    else
      let rl =
        List.map
          (fun (p, e) →
             if p mod 4 = 3 then {sol_ab = (p, 0); sol_pow = e / 2}
             else {sol_ab = resolve_2sq_for_prime_4k_1_or_2 p; sol_pow = e})
          pd
      in
      solutions n rl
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
     ("-r", Arg.Int BigNum.set_radix, " Set radix");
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
