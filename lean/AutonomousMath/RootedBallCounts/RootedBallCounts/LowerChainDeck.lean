import RootedBallCounts.LowerChainOld

/-! Equality of rooted induced decks after replacing corresponding edges by
chains. Only a single pair of corresponding marked edges is needed. -/

namespace RootedBallCounts.Chain
open SimpleGraph Patch Caterpillar

variable {A : Type} {G H : SimpleGraph A} {a b : A} {d k R : ℕ}

theorem edit (hd : 3 ≤ d) (hc : G.Connected) (he : G.Adj a b) (k : ℕ) :
    Edit G (graph G a b d k) a := by
  have hb : G.dist a b = 1 := dist_eq_one_iff_adj.mpr he
  refine ⟨connected hd hc _ _ _,?_,?_⟩
  · rintro (x|u) (y|v) h
    · exact (dist_eq_one_iff_adj.mpr (show G.Adj x y from h.1)).le
    · change G.dist x a ≤ 1
      rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
      · simp
      · rw [dist_comm]; exact hb.le
    · change G.dist a y ≤ 1
      rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
      · simp
      · exact hb.le
    · change G.dist a a ≤ 1
      simp
  · intro x hx
    have ha : x ≠ a := by intro e; subst x; simp at hx
    have hb' : x ≠ b := by intro e; subst x; omega
    rintro (y|v)
    · change (G.Adj x y ∧ ¬Pair a b x y) ↔ _
      simp [Pair,ha,hb']
    · change Hit a b x v ↔ _
      simp [Hit,ha,hb']

theorem near_iff (hg : G.Connected) (hh : H.Connected) {e : Equiv.Perm A}
    (he : Block.Agrees G H a (2*R+1) e) (x : A) :
    G.dist a x ≤ R+1 ↔ H.dist (e a) (e x) ≤ R+1 := by
  constructor
  · intro hx
    have h := propagate hg a
      (fun u n => G.dist a u ≤ n ∧ H.dist (e a) (e u) ≤ n)
      (by simp) (by
        rintro x y n hn ⟨h₁,h₂⟩ hxy
        have := next_le a hxy
        have := next_le (e a) ((he x (by omega) y).mpr hxy)
        omega) x hx
    exact h.2.trans hx
  · intro hx
    have h := propagate hh (e a) (fun u n => G.dist a (e.symm u) ≤ n)
      (by simp) (by
        intro x y n hn h₁ hxy
        have ha := he (e.symm x) (by omega) (e.symm y)
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at ha
        exact (next_le a (ha.mp hxy)).trans (Nat.succ_le_succ h₁)) (e x) hx
    rw [Equiv.symm_apply_apply] at h
    exact h.trans hx

theorem restrict_deck [Fintype A] (hg : G.Connected) (hh : H.Connected)
    (he : SameGraphDeck (2*R+2) G H) : SameGraphDeck R G H := by
  obtain ⟨f,hf⟩ := he
  refine ⟨f,fun x => ?_⟩
  obtain ⟨e,hx,ha⟩ := Block.extend (R := 2*R+1) hg
    (show Match (2*R+2) G H x (f x) from hf x)
  change Match R G H x (f x)
  rw [← hx]
  apply local_match hg hh x e.toEmbedding
  intro y hy z
  obtain ⟨u,rfl⟩ := e.surjective z
  change H.Adj (e y) (e u) ↔ ∃ v, G.Adj y v ∧ e v = e u
  rw [ha y (by omega)]
  simp

theorem edited [Fintype A] (hd : 3 ≤ d) (hg : G.Connected) (hh : H.Connected)
    (he : SameGraphDeck (2*R+2) G H) (hab : G.Adj a b) (k : ℕ) :
    ∃ u v, H.Adj u v ∧ SameGraphDeck R (graph G a b d k) (graph H u v d k) := by
  have h₀ := restrict_deck hg hh he
  obtain ⟨f,hf⟩ := he
  obtain ⟨e,_,ha⟩ := Block.extend (R := 2*R+1) hg
    (show Match (2*R+2) G H a (f a) from hf a)
  have h' := (ha a (by simp) b).mpr hab
  refine ⟨e a,e b,h',edit_deck hg hh h₀ (edit hd hg hab k) (edit hd hh h' k) e
    (near_iff hg hh ha) ha ?_⟩
  rintro (x|u) hx (y|v)
  · change G.dist a x ≤ 2*R+1 at hx
    change (H.Adj (e x) (e y) ∧ ¬Pair (e a) (e b) (e x) (e y)) ↔
      (G.Adj x y ∧ ¬Pair a b x y)
    simp only [Pair,ha x hx,e.injective.eq_iff]
  · change Hit (e a) (e b) (e x) v ↔ Hit a b x v
    simp only [Hit,e.injective.eq_iff]
  · change Hit (e a) (e b) (e y) u ↔ Hit a b y u
    simp only [Hit,e.injective.eq_iff]
  · rfl

end RootedBallCounts.Chain
