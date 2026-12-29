import ShiftGraphs.Phase

/-! # Repeated labels yield genuine periods -/
namespace ShiftGraphs
variable {A : Type} {D : A → A → Prop} {p n b K H M : ℕ} {x : Word A}

theorem extend_middle (h : 0 < p) (u : p ≤ b)
    (e : ∀ j, M ≤ j → j+M+p < n → x j = x (j+p)) : Periodic n M b x := by
  let z : ℤ → A := fun i => x (M+((i-M)%(p:ℤ)).toNat)
  have period : Period z p := by
    intro i
    dsimp only [z]
    rw [show i+p-(M:ℤ) = i-M+p by omega, Int.add_emod_right]
  refine ⟨z,p,h,u,period,?_⟩
  intro i lo hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases li : i < M+p
    · dsimp only [z]
      rw [Int.emod_eq_of_lt (by omega) (by omega), show M+((i:ℤ)-M).toNat = i by omega]
    · have eq := e (i-p) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at eq
      rw [← eq, ih (i-p) (by omega) (by omega) (by omega), ← period ((i-p:ℕ):ℤ),
        show ((i-p:ℕ):ℤ)+p = i by omega]

theorem repeated {c : Word A → Fin K}
    (hn : p+2*H=n) (co : Core D p b c) (vx : Valid D n x)
    {i j : ℕ} (hi : i ≤ 2*H) (hj : j ≤ 2*H) (hij : i < j) (hj' : j ≤ i+b)
    (he : labels c x i = labels c x j) : Periodic n (2*H+6*b) b x := by
  have e := co (drop x i) (drop x j)
    (vx.drop (by omega)) (vx.drop (by omega)) he ((j:ℤ)-i) (by omega) (by omega)
    (fun u v _ _ h => congrArg x (show u+i=v+j by omega))
    (fun u v _ _ h => congrArg x (show u+i=v+j by omega))
  apply extend_middle (p := j-i) (by omega) (by omega)
  intro t lo ht
  have e' := e (t-i) (by omega) (by omega)
  unfold drop at e'
  rwa [Nat.sub_add_cancel (by omega), show t-i+j=t+(j-i) by omega] at e'

end ShiftGraphs
