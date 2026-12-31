import Light.Layer

namespace Light.Slit

/-- The active part of each cell is strictly interior, so adjacent cuts
are separated even if the cells have a common endpoint. -/
inductive Layout (mesh : ℝ) : ℝ → ℝ → ℝ → Set (ℝ × ℝ) → Prop
  | cell {a b x y : ℝ} (left : a < x) (pos : x < y) (right : y < b)
      (fine : y-x ≤ mesh) : Layout mesh a b (y-x) {(x,y)}
  | join {a b c u v : ℝ} {T U : Set (ℝ × ℝ)}
      (l : Layout mesh a b u T) (r : Layout mesh b c v U) :
      Layout mesh a c (u+v) (T ∪ U)

variable {mesh a b r w : ℝ} {T : Set (ℝ × ℝ)}

theorem Layout.positive (l : Layout mesh a b w T) : a < b := by
  induction l with
  | cell => linarith
  | join _ _ u v => exact u.trans v

theorem Layout.internal (l : Layout mesh a b w T) :
    ∀ p ∈ T, a < p.1 ∧ p.1 < p.2 ∧ p.2 < b ∧ p.2-p.1 ≤ mesh := by
  induction l with
  | cell hx hy hz hm =>
    rintro p hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    exact ⟨hx,hy,hz,hm⟩
  | join l m il im =>
    rintro p (h|h)
    · obtain ⟨x,y,z,u⟩ := il p h
      exact ⟨x,y,z.trans m.positive,u⟩
    · obtain ⟨x,y,z,u⟩ := im p h
      exact ⟨l.positive.trans x,y,z,u⟩

theorem Layout.finite (l : Layout mesh a b w T) : T.Finite := by
  induction l with
  | cell => exact Set.finite_singleton _
  | join _ _ u v => exact u.union v

theorem Layout.separated (l : Layout mesh a b w T) :
    ∀ p ∈ T, ∀ q ∈ T, p = q ∨ p.2 < q.1 ∨ q.2 < p.1 := by
  induction l with
  | cell => simp
  | join l m il im =>
    rintro p (hp|hp) q (hq|hq)
    · exact il p hp q hq
    · exact .inr (.inl ((l.internal p hp).2.2.1.trans (m.internal q hq).1))
    · exact .inr (.inr ((l.internal q hq).2.2.1.trans (m.internal p hp).1))
    · exact im p hp q hq

theorem Layout.unit (pos : 0 < r) (less : r < 1) (len : a < b) (sh : b-a ≤ mesh) :
    ∃ T, Layout mesh a b (r*(b-a)) T := by
  let x := a+(1-r)*(b-a)/2
  let y := b-(1-r)*(b-a)/2
  have e : y-x = r*(b-a) := by unfold y x; ring
  have h := mul_pos (sub_pos.mpr less) (sub_pos.mpr len)
  rw [← e]
  exact ⟨_,.cell (by unfold x;linarith) (sub_pos.mp (e.symm ▸ (mul_pos pos (sub_pos.mpr len))))
    (by unfold y;linarith) (by rw [e]; linarith)⟩

theorem Layout.plain (pos : 0 < r) (less : r < 1) (hm : 0 < mesh) (len : a < b) :
    ∃ T, Layout mesh a b (r*(b-a)) T := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((b-a)/mesh)
  have sh : b-a ≤ ((n:ℝ)+1)*mesh := by linarith [(div_le_iff₀ hm).mp hn]
  clear hn
  induction n generalizing a with
  | zero =>
    exact Layout.unit pos less len (by simpa using sh)
  | succ n ih =>
    by_cases h : b-a ≤ mesh
    · exact Layout.unit pos less len h
    rw [Nat.cast_succ] at sh
    obtain ⟨T,l⟩ := Layout.unit pos less (show a < a+mesh by linarith) (by linarith : a+mesh-a ≤ mesh)
    obtain ⟨U,u⟩ := ih (a := a+mesh) (by linarith) (by linarith)
    rw [show r*(b-a) = r*(a+mesh-a)+r*(b-(a+mesh)) by ring]
    exact ⟨_,l.join u⟩

def Avoids (T : Set (ℝ × ℝ)) (F : Set ℝ) : Prop :=
  ∀ p ∈ T, ∀ z ∈ F, z ∉ Set.Icc p.1 p.2

/-- No separation between the forbidden points and no lower bound
on the maximum slot size is needed. The retained length is exact. -/
theorem subdivision (pos : 0 < r) (less : r < 1) (hm : 0 < mesh) (len : a < b)
    {F : Set ℝ} (fin : F.Finite) :
    ∃ T, Layout mesh a b (r*(b-a)) T ∧ Avoids T F := by
  induction F, fin using Set.Finite.induction_on generalizing a b with
  | empty =>
    obtain ⟨T,hT⟩ := Layout.plain pos less hm len
    exact ⟨_,hT,by simp [Avoids]⟩
  | @insert x F _ _ ih =>
    by_cases cut : a < x ∧ x < b
    · obtain ⟨T,l,lt⟩ := ih cut.1
      obtain ⟨U,u,ut⟩ := ih cut.2
      rw [show r*(b-a) = r*(x-a)+r*(b-x) by ring]
      refine ⟨_,l.join u,?_⟩
      rintro p (hp|hp) z (rfl|hz) h
      · exact (l.internal p hp).2.2.1.not_ge h.2
      · exact lt p hp z hz h
      · exact (u.internal p hp).1.not_ge h.1
      · exact ut p hp z hz h
    obtain ⟨T,l,lt⟩ := ih len
    refine ⟨_,l,?_⟩
    rintro p hp z (rfl|hz) h
    · exact cut ⟨(l.internal p hp).1.trans_le h.1,h.2.trans_lt (l.internal p hp).2.2.1⟩
    · exact lt p hp z hz h

end Light.Slit
