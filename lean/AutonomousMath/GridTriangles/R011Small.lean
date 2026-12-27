import R011Large
namespace Resta
def vectors (r : Nat) : List Vec :=
  (List.range (r+1)).flatMap fun x : Nat =>
    ((List.range (2*r+1)).map (fun i : Nat => ((x:ℤ), (i:ℤ)-r))).filter
      (fun v => decide (Int.gcd v.1 v.2 = 1))

instance checkValid (m : ℤ) (u v w : Vec) : Decidable (Valid m u v w) := by
  unfold Valid Optimal pattern
  infer_instance

def accepts (m : ℤ) (u v w : Vec) : Bool :=
  if 1 ≤ minor v w ∧ minor v w ≤ minor w u ∧ minor w u ≤ minor u v then
    decide (Valid m u v w)
  else true

def finiteTest (r : Nat) : Bool :=
  let V := vectors r
  V.all fun u => V.all fun v => V.all fun w => accepts r u v w

theorem verified : ((List.range 11).all (fun i => finiteTest (3+i))) = true := by
  native_decide

theorem contained {m : ℤ} (hm : 3 ≤ m) (u : Vec) (h : Inside m u)
    (pos : 0 ≤ u.1) (g : Int.gcd u.1 u.2=1) : u ∈ vectors m.toNat := by
  unfold Inside X Y mag at h
  simp only [vectors,List.mem_flatMap,List.mem_range,List.mem_filter,List.mem_map,decide_eq_true_eq]
  refine ⟨u.1.toNat,by grind,⟨(u.2+m).toNat,by grind,?_⟩,g⟩
  exact Prod.ext (by simp;omega) (by simp;grind)

theorem allSizes (m : ℤ) (hm : 3 ≤ m) (u v w : Vec)
    (hu : Inside m u) (hv : Inside m v) (hw : Inside m w)
    (xu : 0 ≤ u.1) (xv : 0 ≤ v.1) (xw : 0 ≤ w.1)
    (pu : Int.gcd u.1 u.2=1) (pv : Int.gcd v.1 v.2=1) (pw : Int.gcd w.1 w.2=1)
    (a : 1 ≤ minor v w) (ab : minor v w ≤ minor w u) (bc : minor w u ≤ minor u v) :
    Valid m u v w := by
  by_cases high : 14 ≤ m
  · apply large m u v w high hu hv hw _ a ab bc
    intro d du eu
    have h := Int.dvd_coe_gcd du eu
    rwa [pu,Int.ofNat_one] at h
  have r := List.all_eq_true.mp verified (m.toNat-3) (List.mem_range.mpr (by omega))
  rw [show 3+(m.toNat-3)=m.toNat by omega] at r
  unfold finiteTest at r
  have z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp r u
    (contained hm u hu xu pu)) v (contained hm v hv xv pv)) w (contained hm w hw xw pw)
  change accepts (m.toNat:ℤ) u v w = true at z
  rw [Int.toNat_of_nonneg (by omega), accepts, ite_eq_left ⟨a,ab,bc⟩] at z
  exact of_decide_eq_true z

#print axioms allSizes
end Resta
