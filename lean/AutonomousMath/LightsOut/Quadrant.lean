import Strip
namespace Boyles.Lift
variable {f g : Board}

structure Small (f : Board) : Prop where
  eq : Eqn 1 f
  left : ∀ i, f i 0=false
  right : ∀ i, f i 6=false
  bottom : ∀ j, f 0 j=false
  top : ∀ j, f 6 j=false

theorem stripUnique (u : Small f) (v : Small g) (a : f 1 1=g 1 1) (b : f 1 2=g 1 2) :
    ∀ i : Nat, row f i=row g i := by
  have same : row f 1=row g 1 := by
    have x := firstTwo _ (constraint u.eq u.left u.right u.bottom u.top)
    have y := firstTwo _ (constraint v.eq v.left v.right v.bottom v.top)
    exact x.trans (Eq.trans (by simp [row,a,b]) y.symm)
  have init : row f 0=row g 0 := by simp [row,u.bottom,v.bottom]
  have go (i : Nat) : row f i=row g i ∧ row f ((i:Int)+1)=row g ((i:Int)+1) := by
    induction i with
    | zero => exact ⟨init,same⟩
    | succ i ih =>
      rw [Int.natCast_succ]
      refine ⟨ih.2,?_⟩
      rw [next u.eq u.left u.right,next v.eq v.left v.right,Int.add_sub_cancel,ih.1,ih.2]
  exact fun i => (go i).1

theorem across (u : Eqn 1 f) (i j : Int) :
    f i (j+1)=(f i j ^^ f i (j-1) ^^ f (i+1) j ^^ f (i-1) j) := by
  have h := congrFun (congrFun u i) j
  unfold add X Y at h
  rw [Bool.xor_comm] at h
  exact push _ _ _ _ _ h

theorem quadrant (u : Small f) (v : Small g) (a : f 1 1=g 1 1) (b : f 1 2=g 1 2)
    (i j : Int) (lo : 0≤i) (hi : 0≤j) : f i j=g i j := by
  have go (n : Nat) : ∀ k : Nat, f k n=g k n ∧ f k ((n:Int)+1)=g k ((n:Int)+1) := by
    induction n with
    | zero =>
      intro k
      exact ⟨(u.left _).trans (v.left _).symm,congrArg Row.a (stripUnique u v a b k)⟩
    | succ n ih =>
      intro k
      rw [Int.natCast_succ]
      refine ⟨(ih k).2,?_⟩
      cases k with
      | zero => exact (u.bottom _).trans (v.bottom _).symm
      | succ k =>
        rw [across u.eq,across v.eq,Int.add_sub_cancel,(ih (k+1)).1,(ih (k+1)).2]
        rw [Int.natCast_succ,Int.add_sub_cancel,(ih k).2]
        exact congrArg (fun x =>
          g ((k:Int)+1) ((n:Int)+1) ^^ g ((k:Int)+1) n ^^ x ^^ g k ((n:Int)+1)) (ih (k+2)).2
  simpa [Int.toNat_of_nonneg lo,Int.toNat_of_nonneg hi] using (go j.toNat i.toNat).1

#print axioms quadrant
end Boyles.Lift
