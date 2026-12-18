(* Find the two squares of Fermat two squares' theorem
   Code stolen from the Rocq version and rewritten in OCaml
   in order to try to ameliorate and simplify it. *)

value bsort le la = List.sort (fun a b → if le a b then -1 else 1) la;

value rec string_of_list_sep_semi soe s =
  fun
  | [] → s
  | [a] → s ^ soe a
  | [a :: l] → s ^ soe a ^ string_of_list_sep_semi soe "; " l
  end
;
value string_of_list string_of_elem l =
  string_of_list_sep_semi string_of_elem "[" l ^ "]"
;

value string_of_list_int = string_of_list string_of_int;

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

nat_mul_mod 65536 65536 235956232074457457;
BigNum.(of_int 4294967296 * of_int 4294967296);

  Ça devrait être 5x17x2405784461170333. Mais celui-ci vaut :
  $ ./factor '5*17*2405784461170333'
  204491679199478305: 5 17 2405784461170333*

  204491679199478272 vs
  204491679199478305

  Proche mais faux, probablement à cause du calcul flottant.
  Donc mul_add_div à revoir...
 *)

module BigNum =
  struct
    type t = {num : list int};
    value max_radix = int_of_float (sqrt (float max_int));
    value radix = ref 10;
    value set_radix r =
      if r < 0 then invalid_arg "BigNum.set_radix: radix must be positive"
      else if r < 2 then invalid_arg "BigNum.set_radix: radix must be >= 2"
      else if max_radix < r then
        invalid_arg
          (Printf.sprintf "BigNum.set_radix: radix must be ≤ %d" max_radix)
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
            | Some y →
(* ah bin non, x * y peut déborder ! *)
                convol_prod la lb i (acc + x * y) (j + 1)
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
(*
if a ≥ max_int / r then failwith (Printf.sprintf "glop %d * %d mod %d" a r b) else
*)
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
      else
let u =
        to_int' 2 (modulo' 2 (mul_nat 2 a b).num c)
in
(*
let _ = Printf.eprintf "int_mul_mod %d %d %d = %d\n%!" a b c u in
*)
u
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
    value \+ = add;
    value \- = sub;
    value \* = mul;
    value \/ la b = quotient la b;
    value \mod la b = modulo la b;
  end;
(*
./fermat_2sq.out -r 1000000000 235956232074457457
./fermat_2sq.out 235956232074457457
235956232074457457=1²+0²
*)

(* BigNum.(of_int 239 * of_int 4649 + of_int 18) *)

value sqrt_max_int = int_of_float (sqrt (float max_int));

BigNum.(set_radix max_radix);

(* a * b mod c *)
value nat_mul_mod a b c =
  BigNum.(to_int ((of_int a * of_int b) mod c))
;

(*
problem:
# nat_mul_mod 4294967296 4294967296 235956232074457457;
- : int = 0
*)

(* a² / b *)
value squ_div a b =
let r = BigNum.radix.val in
let _ = BigNum.set_radix 2 in
let v = try
  (* a² = b (a² / b) + a² mod b *)
  let n = BigNum.of_int a in
(*
let _ = Printf.eprintf "squ_div %d %d\n%!" a b in
*)
let r =
  BigNum.(to_int (n * n / b))
in
(*
let _ = Printf.eprintf "squ_div %d %d = %d\n%!" a b r in
*)
r
with e → do {BigNum.set_radix r; raise e}
in
let _ = BigNum.set_radix r in
v
;

(*
problem:
# squ_div 219661298626971628 235956232074457457;

# value x = 219661298626971628;                     
value x : int = 219661298626971628
# BigNum.(of_int x * of_int x / 235956232074457457);
Exception:
Failure "BigNum.quotient, too big mul: 10462786478022524 * 2147483648".
*)

(*
(* (a ^ b mod c *)
value rec nat_pow_mod a b c =
  BigNum.((of_int a ** b) mod c)
;
*)

(* problem:
# nat_pow_mod 4294967296 3686816126163397 235956232074457457;
- : int = 0
*)

(* problem:
./fermat_2sq.out 5000000000053
5000000000053=2106998²+45402²

c'est faux, le bon résultat est
./resolve_2sq 5000000000053
5000000000053=2235607²+45402²
*)

(* a ^ b mod c *)
value rec nat_pow_mod a b c =
(*
let _ = Printf.eprintf "compute nat_pow_mod %d %d %d\n%!" a b c in
*)
let r =
  match b with
  | 0 → 1
  | _ →
      let aac = nat_mul_mod a a c in
(*
let _ = Printf.eprintf "aac = nat_mul_mod %d %d %d = %d\n%!" a a c aac in
*)
      if b mod 2 = 0 then
        nat_pow_mod aac (b / 2) c
      else
        let aac2 = nat_pow_mod aac (b / 2) c in
        nat_mul_mod a aac2 c
  end
in
(*
let _ = Printf.eprintf "nat_pow_mod %d %d %d = %d\n%!" a b c r in
*)
r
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

value primitive_root_mod p = primitive_root_mod_loop p p 2;

value sqrt_opp_1_mod p =
let r =
  let g = primitive_root_mod p in
(*
let _ = Printf.eprintf "primitive_root_mod %d = %d\n%!" p g in
*)
  nat_pow_mod g ((p - 1) / 4) p
in
(*
let _ = Printf.eprintf "sqrt_opp_1_mod %d = %d\n%!" p r in
*)
r
;
(*
sqrt_opp_1_mod 235956232074457457 = 0;
value p = 235956232074457457;
value g = 2;
nat_pow_mod g ((p - 1) / 4) p;
nat_pow_mod 2 58989058018614364 235956232074457457;
nat_mul_mod 4294967296 4294967296 235956232074457457;
BigNum.({num=[4; 0; 0]} mod 235956232074457457);
BigNum.(eucl_div_int {num = [4; 0; 0]} 235956232074457457);
BigNum.(eucl_div_int {num = [8589934592; 0]} 235956232074457457);

D'après le répertoire factor, on a :
p=235956232074457457 i=16294933447485829
*)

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

(* glop i x y m = |ix-y|/m *)
value glop i x y m =
  (* x=mq+r
     i=mq'+r'     
     (ix-y)/m = ((mq'+r')(mq+r)-y)/m =
     (m²qq'+m(qr'+rq')+rr'-y)/m -
     mqq'+qr'+rq'+(rr'-y)/m
  *)
  let q = x / m in
  let q' = i / m in
  let r = x mod m in
  let r' = i mod m in
  m * q * q' + q * r' + r * q' + (r * r' - y) / m
;

value rec resolve_2sq_from_list p i m xyl =
  match xyl with
  | [(x, y) :: xyl'] →
(*
let _ = Printf.eprintf "test 1 : (%d+%d*%d)%%%d\n%!" x i y m in
*)
      if (x + BigNum.int_mul_mod i y m) mod m = 0 then
        (* p=((y-ix)/m)²+((x+iy)/m)² *)
(*
let _ = Printf.eprintf "avan = %d\n%!" (nat_diff y (i * x) / m) in
*)
let _ = Printf.eprintf "glop = %d\n%!" (glop i x y m) in
(*
let _ = Printf.eprintf "voyons... %d > 0 ?\n%!" (i mod m * (x mod m)) in
*)
(*
        let a = nat_diff y (i * x) / m in
*)
        let a = glop i x y m in
(**)
        let b = (x + i * y) / m in
(*
        let a = BigNum.(to_int ((of_int i * of_int x - of_int y) / m)) in
        let b = (x + i * y) / m in
*)
(**)
let _ = Printf.eprintf "1/ %d=%d²+%d²\n%!" p a b in
(**)
        Some (a, b)
      else
(*
let _ = Printf.eprintf "test 2 : (%d+%d*%d)%%%d\n%!" y i x m in
*)
        if (y + BigNum.int_mul_mod i x m) mod m = 0 then
        (* p=((y+ix)/m)²+((x-iy)/m)² *)
(**)
(*
        let a = (y + i * x) / m in
        let b = nat_diff x (i * y) / m in
*)
        let a = (y + i * x) / m in
(* problem:
./fermat_2sq.out 10000000000273
*)
(* autre glop pour a !!!!!!!!!!!!! *)
        let b = glop i y x m in
(*
        let a = (y + i * x) / m in
        let b = BigNum.(to_int ((of_int i * of_int y - of_int x) / m)) in
*)
(**)
let _ = Printf.eprintf "2/ %d=%d²+%d²\n%!" p a b in
(**)
        Some (a, b)
      else
(*
let _ = Printf.eprintf "test 1 et 2 : échec\n%!" in
*)
(*
let _ = Printf.eprintf "voyons plus loin pour p=%d\n%!" p in
let _ = Printf.eprintf "car (x+iy) mod m = %d\n%!" ((x + i * y) mod m) in
let _ = Printf.eprintf "    (y+ix) mod m = %d\n%!" ((y + i * x) mod m) in
let _ = Printf.eprintf "avec x = %d y = %d i = %d m= %d\n%!" x y i m in
let _ = Printf.eprintf "./factor '(%d+%d*%d)%%%d'\n%!" x i y m in
let _ = Printf.eprintf "./factor '(%d+%d*%d)%%%d'\n%!" y i x m in
*)
        resolve_2sq_from_list p i m xyl'
  | [] →
(*
let _ = Printf.eprintf "ah bin non, je trouve pas pour p=%d\n%!" p in
*)
      None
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
(*
let _ = Printf.eprintf "p=%d i=%d m=%d\n%!" p i m in
*)
        if m = 1 then Some (i, 1)
        else
          let xyl = resolve_2sq_loop it' m in
          resolve_2sq_from_list p i m xyl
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
