import States
namespace Cooling65.Packing

def idx (N : Nat) (x : State) :=
  encode N 57 (fun i => ⟨min N (field x i),by omega⟩)

theorem idxBound (N : Nat) (x : State) : idx N x < (N+1)^57 :=
  encBound N _ _

def digit (N : Nat) : Nat → Nat → Nat
  | 0,v => v%(N+1)
  | i+1,v => digit N i (v/(N+1))

theorem digit_encode (N w : Nat) (g : Word N w) (i : Nat) (hi : i<w) :
    digit N i (encode N w g) = (g ⟨i,hi⟩).val := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    cases i with
    | zero =>
      rw [encode,digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (g 0).isLt]
      rfl
    | succ i =>
      rw [encode,digit,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (g 0).isLt,Nat.zero_add]
      exact ih _ _ (by omega)

def unpackGroup (f : Nat → Nat) : Group :=
  ⟨fun i => ⟨f i.val,f (i.val+6)⟩,f 12⟩

theorem unpackGroup_eq (z : Group) (f : Nat → Nat)
    (h : ∀ i, i<13 → f i=slotField z i) : unpackGroup f=z := by
  have hn : f 12=z.need := by simpa [slotField] using h 12 (by decide)
  have eq : (fun i : Fin 6 => (⟨f i.val,f (i.val+6)⟩ : Gap))=z.gap := by
    funext i
    have lo := h i.val (by omega)
    have hi := h (i.val+6) (by omega)
    simp [slotField,i.isLt] at lo
    simp [slotField,show ¬ i.val+6<6 by omega,show i.val+6<12 by omega] at hi
    rw [lo,hi]
  unfold unpackGroup
  rw [eq,hn]

def unpack (N v : Nat) : State :=
  let f := fun i => digit N i v
  ⟨f 0,f 1,(f 2,f 3),f 4,fun j =>
    if j<4 then unpackGroup (fun i => f (5+4*i+j)) else empty⟩

theorem unpack_idx {N : Nat} {x : State} (h : Safe N x) :
    unpack N (idx N x)=x := by
  have read (i : Nat) (hi : i<57) : digit N i (idx N x)=field x i := by
    rw [idx,digit_encode _ _ _ _ hi]
    exact Nat.min_eq_right (field_bound h _)
  have part (j : Nat) : (unpack N (idx N x)).S j=x.S j := by
    dsimp only [unpack]
    split
    · next sm =>
      apply unpackGroup_eq
      intro i hi
      rw [read _ (by omega)]
      let a := 5+4*i+j
      have p1 : (a-5)%4 = j := by unfold a;omega
      have p2 : (a-5)/4 = i := by unfold a;omega
      have big : 5≤a := by unfold a;omega
      change field x a=_
      simp only [field,ite_eq_right (show a≠0 by omega),ite_eq_right (show a≠1 by omega),
        ite_eq_right (show a≠2 by omega),ite_eq_right (show a≠3 by omega),
        ite_eq_right (show a≠4 by omega),p1,p2]
    exact (h.blank j (by omega)).symm
  have ext (a b : State) (h1 : a.fuel=b.fuel) (h2 : a.k=b.k) (h3 : a.p=b.p)
      (h4 : a.remaining=b.remaining) (h5 : a.S=b.S) : a=b := by
    cases a; cases b; simp_all
  exact ext _ _ (read 0 (by decide)) (read 1 (by decide))
    (Prod.ext (read 2 (by decide)) (read 3 (by decide))) (read 4 (by decide)) (funext part)

def tab (N : Nat) (f : State → Bool) :=
  (List.range ((N+1)^57)).map fun i => f (unpack N i)

def lookup (N : Nat) (T : List Bool) (x : State) := (T[idx N x]?).getD false

theorem tab_lookup {N : Nat} {x : State} (h : Safe N x) (f : State → Bool) :
    lookup N (tab N f) x=f x := by
  have i : idx N x < (List.range ((N+1)^57)).length := by
    rw [List.length_range];exact idxBound _ _
  unfold lookup tab
  rw [List.getElem?_map,List.getElem?_eq_getElem i,List.getElem_range]
  dsimp only [Option.map,Option.getD]
  rw [unpack_idx h]

#print axioms tab_lookup
end Cooling65.Packing

