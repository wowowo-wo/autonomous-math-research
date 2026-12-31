import Light.TwinBounds

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

inductive Walk (p : Plan) : V → V → ℝ → Prop where
  | nil (x : V) : Walk p x x 0
  | step {j : ℕ} {x y : V} (e : E p j x y) : Walk p x y (d p j)
  | flip {x y : V} {t : ℝ} (h : Walk p x y t) : Walk p y x t
  | cat {x y z : V} {r t : ℝ} (h : Walk p x y r) (g : Walk p y z t) : Walk p x z (r+t)

variable {r t : ℝ}

theorem Walk.bound (h : Walk p x y r) (k : ℕ) : dist (x k) (y k) ≤ r := by
  induction h with
  | nil => simp
  | step e => exact e.sound.2 k
  | flip _ ih => rw [dist_comm]; exact ih
  | cat _ _ ih ik => exact (dist_triangle _ _ _).trans (add_le_add ih ik)

theorem along (f : ℕ → V) (k : ℕ) (h : ∀ l < k, E p j (f l) (f (l+1))) :
    Walk p (f 0) (f k) (k*d p j) := by
  induction k with
  | zero => simpa using Walk.nil (p:=p) (f 0)
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih (fun l hl => h l (by omega))).cat (.step (h k (by omega)))

def Near (p : Plan) (x y : V) (t : ℝ) := ∃ r ≤ t, Walk p x y r

theorem Near.mono (h : Near p x y r) (le : r ≤ t) : Near p x y t := by
  obtain ⟨s,hs,g⟩ := h
  exact ⟨s,hs.trans le,g⟩

theorem Near.add (h : Near p x y r) (k : Near p y z t) : Near p x z (r+t) := by
  obtain ⟨s,hs,g⟩ := h
  obtain ⟨v,hv,l⟩ := k
  exact ⟨s+v,add_le_add hs hv,g.cat l⟩

theorem E.branch_near (e : E p j x y) {i : ℕ} (hi : i ≤ (p j).w)
    {k : ℕ} (hk : k ≤ 2*(p j).n) :
    Near p x (branch p j x y i k) (d p j) := by
  have h := along (branch p j x y i) k (fun l hl => e.branch_step hi (by omega))
  rw [e.left] at h
  refine ⟨_,?_,h⟩
  apply le_trans _ (ratio p j).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (dp p _).le

theorem E.cross_near (e : E p j x y) {k : ℕ} (hk : k ≤ 2*(p j).w) :
    Near p x (cross p j x y k) (2*d p j) := by
  have h := along (cross p j x y) k (fun l hl => e.cross_step (by omega))
  have a := e.branch_near (i:=0) (Nat.zero_le _) (k:=(p j).n) (by omega)
  rw [mid x y (Nat.zero_le _),Nat.mul_zero] at a
  rw [two_mul]
  refine a.add ⟨_,?_,h⟩
  apply le_trans _ (ratio p j).le
  have hl : k ≤ 2*(p j).n := by have := (p j).small; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (dp p _).le

theorem parent (e : E p (j+1) x y) :
    ∃ a b, E p j a b ∧ Near p a x (2*d p j) ∧ Near p a y (2*d p j) := by
  obtain ⟨a,b,h,⟨i,hi,k,hk,g⟩|⟨k,hk,g⟩⟩ := children e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    have le : d p j ≤ 2*d p j := by linarith [dp p j]
    exact ⟨a,b,h,(h.branch_near hi hk.le).mono le,(h.branch_near hi hk).mono le⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
  exact ⟨a,b,h,h.cross_near hk.le,h.cross_near hk⟩

def Live (p : Plan) (x : V) := ∃ r, Walk p src x r

theorem E.live (e : E p j x y) : Live p x ∧ Live p y := by
  induction j generalizing x y with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,y) = (src,dst) from mem_singleton_iff.mp e)
    exact ⟨⟨_,.nil _⟩,⟨_,.step e⟩⟩
  | succ j ih =>
    obtain ⟨a,b,h,⟨_,_,s⟩,⟨_,_,t⟩⟩ := parent e
    obtain ⟨_,g⟩ := (ih h).1
    exact ⟨⟨_,g.cat s⟩,⟨_,g.cat t⟩⟩

def Inc (p : Plan) (z : V) := ∃ j x y, E p j x y ∧ (x=z ∨ y=z)

theorem base (p : Plan) : E p 0 src dst := mem_singleton _

theorem incident (h : Live p y) : Inc p y := by
  suffices ∀ a b s, Walk p a b s → a=b ∨ Inc p a ∧ Inc p b by
    obtain ⟨r,g⟩ := h
    rcases this _ _ _ g with rfl|q
    · exact ⟨_,_,_,base p,Or.inl rfl⟩
    exact q.2
  intro a b s g
  induction g with
  | nil => exact Or.inl rfl
  | step e => exact Or.inr ⟨⟨_,_,_,e,.inl rfl⟩,⟨_,_,_,e,.inr rfl⟩⟩
  | flip _ ih => exact ih.imp Eq.symm And.symm
  | cat _ _ ih ik =>
    rcases ih with rfl|h
    · exact ik
    rcases ik with rfl|k
    · exact Or.inr h
    exact Or.inr ⟨h.1,k.2⟩

end
end Light.Twin
