import Recover.Scan

/-! # Reconciling the two predictions at each unmeasured pair -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {U S T : Domain X} {P : Goal X} {D : ℕ}
variable {k : Account U P D} {A : Table X} {x y : X} {N : X → Finset X}

theorem reconcile (u : S ⊆ U) (go : Continue k S) (ne : S.Nonempty) (s : Strong k.p S A)
    (next : Phase k S A → Plan P S (k.bill S)) : Plan P S (k.bill S) := by
  have hm := k.met.mono u
  have fix {x y : X} (a : ¬Known S x y)
      (pay : ∀ d ∈ S, A x y = d x y → token k.B d (k.F d) x y) :
      Plan P S (k.bill S) := by
    refine .query x y fun d _ =>
      (go _ ask_sub (unknown_lt ask_sub a known_ask)).mono ?_
    intro e he
    by_cases h : A x y = e x y
    · linarith [k.from_token u ask_sub he a known_ask (pay e he.1 h)]
    have r := k.from_funds ask_sub (s.2 ask_sub e he x y known_ask h)
    have t : (1:ℝ) ≤ D := by exact_mod_cast k.hd
    linarith
  by_cases raw : ∀ i j, ¬Known S i j → A i j = k.B i j
  case neg =>
    push Not at raw
    obtain ⟨i,j,a,b⟩ := raw
    exact fix a fun _ _ h => .inr (.inl (b.symm.trans_eq h))
  by_cases sym : ∀ i j, A i j = A j i
  case neg =>
    push Not at sym
    obtain ⟨i,j,a⟩ := sym
    have h : ¬Known S i j := by
      intro e
      obtain ⟨d,hd⟩ := ne
      apply a
      rw [s.1 d hd _ _ e,s.1 d hd _ _ (e.rev hm),(hm _ hd).symm]
    refine fix h fun d hd e => .inr (.inr (.inl ?_))
    rw [← raw j i (fun t => h (t.rev hm)), (hm _ hd).symm j i, ← e]
    exact a.symm
  by_cases pos : ∀ i j, i ≠ j → 0 < A i j
  · exact next ⟨go,u,s,⟨s.1,sym,fun h => pos _ _ h⟩,raw⟩
  push Not at pos
  obtain ⟨i,j,h,a⟩ := pos
  have bad (d) (hd : d ∈ S) (e : A i j = d i j) : False :=
    a.not_gt (e.symm ▸ (hm d hd).pos h)
  apply fix (x := i) (y := j)
  · intro t
    obtain ⟨d,hd⟩ := ne
    exact bad d hd (s.1 d hd _ _ t)
  exact fun d hd e => (bad d hd e).elim

theorem verify (k : Account U P D) (S : Domain X) (u : S ⊆ U)
    (finish : ∀ T, T ⊆ U → ∀ A, Phase k T A → Plan P T (k.bill T)) :
    Plan P S (k.bill S) := by
  by_cases ne : S.Nonempty
  case neg => exact .empty ne
  by_cases t : P S
  · exact .done t (k.nn u)
  have go : Continue k S := by
    intro T h lt
    exact verify k T (h.trans u) finish
  rcases k.p.step u ne t with ⟨x,y,a,r⟩|⟨A,s⟩
  · refine .query x y fun d _ =>
      (go _ ask_sub (unknown_lt ask_sub a known_ask)).mono ?_
    intro e he
    have eq : ask S x y e = ask S x y d := by ext; simp [ask,he.2]
    have h := r e he.1
    rw [eq] at h
    linarith [k.from_funds ask_sub h]
  exact reconcile u go ne s (finish S u A)
termination_by unknown S

end
end Recover
