import Multicoloring.ArithmeticGraph
import Multicoloring.ArithmeticColors

/-! Coordinate palettes for the complete comparison and addition graph. -/
namespace Multicoloring.Arithmetic.Data

open Finset Color Kneser

variable {ι κ : Type} {g : Data ι κ} {d s : ℕ}

private def colors (s : ℕ) (A : Finset (Fin d)) (i j : Fin 3) :=
  if i = j then cell s i univ else q s A i j

private theorem local_add (a : Fin 3 → ℕ)
    (bound : ∀ i, a i ≤ d) (lo : a 0 + a 1 ≤ a 2) (hi : a 2 ≤ a 0 + a 1 + s) :
    ∃ (v : Fin 3 → Finset (Fin d)) (p : Finset (X d s)),
      (∀ i, (v i).card = a i) ∧ p.card = d ∧
      Disjoint (q s (v 0) 2 0) (q s (v 2) 0 1) ∧
      Disjoint (q s (v 1) 2 0) (q s (v 2) 0 1) ∧
      Disjoint (q s (v 0) 1 0) (q s (v 1) 2 0) ∧
      Disjoint p (q s (v 0) 0 2) ∧ Disjoint p (q s (v 2) 0 1) ∧
      Disjoint p (q s (v 1) 2 0) := by
  obtain ⟨A,B,C,p,ha,hb,hc,rest⟩ := Color.add s lo hi (bound 2)
  exact ⟨![A,B,C],p,fun i => by fin_cases i <;> assumption,rest⟩

private theorem outside (A : Finset (Fin d)) (i j k : Fin 3) (ik : i ≠ k) (jk : j ≠ k) :
    Disjoint (colors s A i j) (cell s k univ) := by
  unfold colors
  split
  · exact sep _ _ _ ik
  exact disjoint_union_left.mpr ⟨sep _ _ _ ik,sep _ _ _ jk⟩

theorem upper {x : ι → ℕ} (h : g.Solves d s x) : Palette g.adj d (3*d+s) := by
  classical
  choose A _ ha using fun i => le_card_iff_exists_subset_card.mp
    (show x i ≤ (univ : Finset (Fin d)).card by simpa using h.1 i)
  choose V P hv hp hac hbc hab hpa hpc hpb using fun k =>
    local_add (fun i => x (g.D k i)) (fun _ => h.1 _) (h.2.2 k).1 (h.2.2 k).2
  let S : Label ι κ → Finset (Fin d)
    | .inl i => A i
    | .inr (k,i) => V k i
  have eq (k : κ) (i : Fin 3) (b : Bool) :
      (S (g.side k i b)).card = x (g.D k i) := by
    cases b
    · exact ha _
    · exact hv _ _
  choose Z hz hz2 hzA hzB using fun k i b =>
    Color.compare s (S (g.side k i b)) (S (g.side k i (!b))) (by rw [eq,eq])
  let W : Vertex ι κ → Finset (X d s)
    | .inl i => cell s i univ
    | .inr (.inl (l,i,j)) => colors s (S l) i j
    | .inr (.inr (.inl (k,i,b))) => Z k i b
    | .inr (.inr (.inr k)) => P k
  apply Palette.reindex (Fintype.equivFinOfCardEq (by simp [X])) W
  · rintro (i|⟨l,i,j⟩|⟨k,i,b⟩|k)
    · simp [W]
    · change (colors s (S l) i j).card = d
      unfold colors
      split
      · simp
      · exact card_q _ _ (by assumption)
    · exact hz k i b
    · exact hp k
  intro i j hij
  apply g.permits (R := fun a b => Disjoint (W a) (W b)) (fun {_ _} h => h.symm) _ hij
  constructor
  · exact fun _ _ ne => sep _ _ _ ne
  · exact fun l i j k h1 h2 => outside _ i j k h1 h2
  · intro l i j ne
    change Disjoint (colors _ _ _ _) (colors _ _ _ _)
    simp only [colors,ne,ne.symm,↓reduceIte]
    exact opposite _ _ _ _ ne
  · intro l
    exact triangle s (S l) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  · intro l
    exact triangle s (S l) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  · intro l
    exact triangle s (S l) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  · change Disjoint (cell s 0 univ) (q s (A g.o) 0 1)
    have full : A g.o = univ := eq_univ_of_card _ (by rw [ha,h.2.1,Fintype.card_fin])
    rw [full,q,compl_univ]
    exact disjoint_union_right.mpr ⟨by simp [cell],sep _ _ _ (by decide)⟩
  · intro k i b
    exact Disjoint.mono_left (hz2 k i b) (disjoint_union_left.mpr
      ⟨sep _ _ _ (by decide),sep _ _ _ (by decide)⟩)
  · exact hzA
  · exact hzB
  · exact hac
  · exact hbc
  · exact hab
  · exact hpa
  · exact hpc
  · exact hpb

end Multicoloring.Arithmetic.Data
