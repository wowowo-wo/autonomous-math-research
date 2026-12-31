import Light.TwinRoutes

namespace Light.Twin
open Set
noncomputable section
variable {p : Plan} {x y z : V} {j : ℕ}

/-- Equal step budget for concatenating walks after a common refinement. -/
def Steps (r : ℝ) (u v : X p) (s : ℝ) : Prop :=
  ∃ (n : ℕ) (f : ℕ → X p), f 0 = u ∧ f n = v ∧
    (∀ i < n, dist (f i) (f (i+1)) ≤ r) ∧ (n : ℝ)*r = s

variable {u v w : X p} {r s t : ℝ}

theorem Steps.nil (u : X p) (r : ℝ) : Steps r u u 0 :=
  ⟨0,fun _ => u,rfl,rfl,by simp,by simp⟩

theorem Steps.flip (a : Steps r u v s) : Steps r v u s := by
  obtain ⟨n,f,h0,hn,h,l⟩ := a
  refine ⟨n,fun i => f (n-i),by simpa using hn,by simpa using h0,?_,l⟩
  intro i hi
  dsimp
  rw [dist_comm, show n-i=n-(i+1)+1 by omega]
  exact h _ (by omega)

theorem Steps.cat (a : Steps r u v s) (b : Steps r v w t) : Steps r u w (s+t) := by
  obtain ⟨n,f,h0,hn,h,l⟩ := a
  obtain ⟨m,g,b0,bm,k,e⟩ := b
  let F (i : ℕ) := if i ≤ n then f i else g (i-n)
  have right (i : ℕ) (hi : n ≤ i) : F i = g (i-n) := by
    rcases hi.eq_or_lt with rfl|hl
    · simp [F,hn,b0]
    simp [F,hl.not_ge]
  refine ⟨n+m,F,by simp [F,h0],by rw [right _ (by omega),Nat.add_sub_cancel_left,bm],
    ?_,by rw [Nat.cast_add,add_mul,l,e]⟩
  intro i hi
  by_cases hl : i < n
  · simpa [F,hl.le,show i+1 ≤ n by omega] using h i hl
  rw [right i (by omega),right _ (by omega),show i+1-n=i-n+1 by omega]
  exact k _ (by omega)

theorem edge.steps (h : edge p j u v) {k : ℕ} (hk : j ≤ k) :
    Steps (d p k) u v (d p j) := by
  induction hk using Nat.decreasingInduction generalizing u v with
  | self =>
    refine ⟨1,fun i => if i=0 then u else v,by simp,by simp,?_,by simp⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using h.le
  | of_succ j _ ih =>
    let f (i : ℕ) := pt p (branch p j u.val v.val 0 i)
    have walk (n : ℕ) (hn : n ≤ 2*(p j).n) :
        Steps (d p k) (f 0) (f n) (n*d p (j+1)) := by
      induction n with
      | zero => simpa using Steps.nil (f 0) (d p k)
      | succ n prev =>
        rw [Nat.cast_succ,add_mul,one_mul]
        exact (prev (by omega)).cat (ih (E.branch_step h (Nat.zero_le _) hn).lift)
    have g := walk _ le_rfl
    unfold f at g
    rw [E.left h,E.right h,pt_val,pt_val,Nat.cast_mul,Nat.cast_ofNat,ratio] at g
    exact g

open Filter in
theorem Walk.steps (g : Walk p x y s) :
    ∀ᶠ k in atTop, Steps (d p k) (pt p x) (pt p y) s := by
  induction g with
  | nil => exact Eventually.of_forall fun _ => Steps.nil _ _
  | @step j x y h => exact (eventually_ge_atTop j).mono fun _ hk => h.lift.steps hk
  | flip _ ih => exact ih.mono fun _ h => h.flip
  | cat _ _ ih ik => exact (ih.and ik).mono fun _ h => h.1.cat h.2

end
end Light.Twin
