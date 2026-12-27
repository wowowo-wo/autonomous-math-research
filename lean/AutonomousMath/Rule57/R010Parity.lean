import R010Even
namespace Sweeps
open Classical
variable {n : Nat} {f g : Bits n → Bits n}

theorem EvenPerm.cat (a : EvenPerm f) (b : EvenPerm g) : EvenPerm (fun x => g (f x)) := by
 induction b with
 | identity => exact a
 | add _ p q r s pq rs ih => exact .add ih p q r s pq rs

theorem flipTwice (i : Fin n) (s : Bits n) : invBit i (invBit i s) = s := by
 funext z;by_cases h : z=i <;> simp [gate,h]
theorem flipNe (i : Fin n) (s : Bits n) : s ≠ invBit i s := by
 intro e;have h := congrFun e i;simp [gate] at h
theorem flipFlip (i j : Fin n) (s : Bits n) :
    invBit i (invBit j s) = invBit j (invBit i s) := by
 funext z;simp [gate]; split <;> split <;> simp

noncomputable def actIf (i : Fin n) (P : Bits n → Prop) (s : Bits n) := if P s then invBit i s else s

theorem diffBool (u v : Bool) (e : u ≠ v) : u = !v := by cases u <;> cases v <;> simp_all

theorem planeEven (i j : Fin n) (ij : i ≠ j) (P : Bits n → Prop)
    (a : ∀ x, P (invBit i x) ↔ P x) (b : ∀ x, P (invBit j x) ↔ P x)
    (fixed : ∀ x y, P x → P y → ∀ z, z ≠ i → z ≠ j → x z = y z) :
    EvenPerm (actIf i P) := by
 by_cases ex : ∃ x, P x
 · obtain ⟨x,hx⟩ := ex
   let y := invBit j x
   have hy : P y := (b x).mpr hx
   have cross : ∀ u v : Bits n, u j ≠ v j → u ≠ v := fun u v d eq => d (congrFun eq j)
   have hxy : x ≠ y := flipNe j x
   have h1 : x ≠ invBit i y := by apply cross; simp [gate,y,Ne.symm ij]
   have h2 : invBit i x ≠ y := by apply cross; simp [gate,y,Ne.symm ij]
   have h3 : invBit i x ≠ invBit i y := injInv (flipTwice i) hxy
   have alt : ∀ u v : Bits n, P u → P v → u j = v j → u = v ∨ u = invBit i v := by
     intro u v pu pv uj
     by_cases e : u i = v i
     · left;funext z
       by_cases h : z=i
       · subst z;exact e
       by_cases d : z=j
       · subst z;exact uj
       exact fixed _ _ pu pv z h d
     right;funext z
     by_cases h : z=i
     · subst z;simp [gate]; exact diffBool _ _ e
     by_cases d : z=j
     · subst z;simp [gate,Ne.symm ij,uj]
     simp [gate,h,fixed _ _ pu pv z h d]
   have formula : actIf i P = (fun s => exchange y (invBit i y) (exchange x (invBit i x) (id s))) := by
     funext s
     by_cases hs : P s
     · have four : (s=x ∨ s=invBit i x) ∨ (s=y ∨ s=invBit i y) := by
         by_cases e : s j = x j
         · exact Or.inl (alt _ _ hs hx e)
         exact Or.inr (alt _ _ hs hy (by simp [y,gate]; exact diffBool _ _ e))
       have nx := flipNe i x
       have ny := flipNe i y
       unfold actIf;rw [ite_eq_left hs]
       rcases four with (rfl|rfl)|(rfl|rfl) <;> simp only [id,exchange,flipTwice] <;> grind
     · have u := (a x).mpr hx
       have v := (a y).mpr hy
       unfold actIf exchange;grind
   rw [formula]
   exact .add .identity _ _ _ _ (flipNe i x) (flipNe i y)
 · have eq : actIf i P = id := by
     funext s; exact ite_eq_right (fun e => ex ⟨s,e⟩)
   rw [eq]; exact .identity
end Sweeps
