import RobustWeights.QueryWeights

/-! # Adaptive distance queries -/

namespace RobustWeights.Query
noncomputable section
open Finset
open scoped Classical ENNReal

variable {X : Type*}

/-- At each reverse chronological history the algorithm either returns its
whole answer or specifies the next ordered pair to query. -/
abbrev Policy (X : Type*) := List ((X × X) × ℝ) → (X → ℝ) ⊕ (X × X)

/-- A terminating run lists all queries in chronological order, including repeats. -/
inductive Run (B : Policy X) (d : Table X) :
    List ((X × X) × ℝ) → List (X × X) → (X → ℝ) → Prop where
  | done {h z} : B h = .inl z → Run B d h [] z
  | ask {h p qs z} : B h = .inr p →
      Run B d ((p, d p.1 p.2) :: h) qs z → Run B d h (p :: qs) z

variable {B : Policy X} {d e : Table X} {qs rs : List (X × X)} {z w : X → ℝ}

theorem Run.agree {h} (r : Run B d h qs z) (s : Run B e h rs w)
    (same : ∀ p ∈ qs, d p.1 p.2 = e p.1 p.2) : qs = rs ∧ z = w := by
  induction r generalizing rs w with
  | done b =>
    cases s with
    | done c => exact ⟨rfl, Sum.inl.inj (b.symm.trans c)⟩
    | ask c _ => cases b.symm.trans c
  | @ask h p tail ans b _ ih =>
    cases s with
    | done c => cases b.symm.trans c
    | ask c t =>
      obtain rfl := Sum.inr.inj (b.symm.trans c)
      rw [← same p (List.mem_cons_self ..)] at t
      obtain ⟨rfl, rfl⟩ := ih t (fun x hx => same x (List.mem_cons_of_mem _ hx))
      exact ⟨rfl, rfl⟩

/-- A nonterminating run costs infinity. -/
def cost (B : Policy X) (d : Table X) : ℝ≥0∞ :=
  if h : ∃ qs, ∃ z, Run B d [] qs z then h.choose.length else ⊤

theorem Run.cost_eq (r : Run B d [] qs z) : cost B d = qs.length := by
  have h : ∃ rs, ∃ w, Run B d [] rs w := ⟨qs, z, r⟩
  rw [cost, dite_eq_left h]
  obtain ⟨w, s⟩ := h.choose_spec
  rw [(s.agree r (fun _ _ => rfl)).1]

/-- The unordered pairs in a transcript. A diagonal query gives a singleton. -/
def queried (qs : List (X × X)) : Finset (Finset X) :=
  (qs.map fun p => ({p.1, p.2} : Finset X)).toFinset

theorem card_queried (qs : List (X × X)) : (queried qs).card ≤ qs.length := by
  unfold queried
  exact List.toFinset_card_le _ |>.trans (by simp)

variable [Fintype X] {a r : ℝ} {W : Rule X a}

def Success (W : Rule X a) (B : Policy X) (d : Table X) : Prop :=
  ∃ qs z, Run B d [] qs z ∧ Accurate (W.w d univ) z

/-- On the equilateral run every successfully distinguished alternative was
either queried or guessed by the output. -/
theorem detects {P : Finset X} (hp : P.card = 2)
    (read : ∀ z, Accurate (W.w (hidden a r P) univ) z → decode z = P)
    (trace : Run B (flat a) [] qs z) (alt : Success W B (hidden a r P)) :
    P = decode z ∨ P ∈ queried qs := by
  obtain ⟨_, _, run', good'⟩ := alt
  by_cases missed : P ∈ queried qs
  · exact Or.inr missed
  have same (p : X × X) (hx : p ∈ qs) : flat a p.1 p.2 = hidden a r P p.1 p.2 := by
    apply unchanged hp
    intro eq
    exact missed (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hx, eq⟩))
  exact Or.inl (read _ (by rwa [(trace.agree run' same).2])).symm

/-- On the equilateral input a deterministic algorithm must query every
unordered pair, even with the two alternative tolerances. -/
theorem deterministic (ha : 0 < a) (h4 : 4 ≤ Fintype.card X)
    (correct : ∀ d, Ultra d → Success W B d)
    (trace : Run B (flat a) [] qs z) :
    (univ : Finset X).powersetCard 2 ⊆ queried qs ∧
      (Fintype.card X).choose 2 ≤ qs.length := by
  obtain ⟨r, hr, hra, read⟩ := W.identify ha h4
  obtain ⟨_, _, run, good⟩ := correct _ (ultra_flat ha)
  have zero : decode z = ∅ := by
    rw [(trace.agree run (fun _ _ => rfl)).2]
    exact W.decode_flat ha h4 good
  have all : (univ : Finset X).powersetCard 2 ⊆ queried qs := by
    intro P hp
    have hp' := (mem_powersetCard.mp hp).2
    exact (detects hp' (read P hp') trace (correct _ (ultra_hidden hr hra.le P))).resolve_left
      (fun h => by simp [h, zero] at hp')
  exact ⟨all, by simpa [card_powersetCard] using (card_le_card all).trans (card_queried qs)⟩

theorem deterministic_exact (ha : 0 < a) (h4 : 4 ≤ Fintype.card X)
    (correct : ∀ d, Ultra d → ∃ qs, Run B d [] qs (W.w d univ)) :
    ∃ qs, Run B (flat a) [] qs (W.w (flat a) univ) ∧
      (univ : Finset X).powersetCard 2 ⊆ queried qs ∧
      (Fintype.card X).choose 2 ≤ qs.length := by
  obtain ⟨qs, trace⟩ := correct _ (ultra_flat ha)
  refine ⟨qs, trace, deterministic (W := W) ha h4 ?_ trace⟩
  intro d hd
  obtain ⟨rs, run⟩ := correct d hd
  exact ⟨rs, _, run, accurate_exact _⟩

end
end RobustWeights.Query
