import RootedBallCounts.LowerBlockChart
import RootedBallCounts.LowerBlockRecover
import RootedBallCounts.LowerBlockDegree

/-! Lifting matched root neighborhoods through the regular replacement. -/

namespace RootedBallCounts.Block
open SimpleGraph Patch Caterpillar
open scoped Classical
variable {A : Type} {G H : SimpleGraph A} {d R : ℕ}
variable {p : Ports G d} {q : Ports H d} {e : Equiv.Perm A}
variable {x : A} {s : A → Equiv.Perm (Fin d)}

theorem adj_lift (he : Agrees G H x (R+1) e)
    (hs : ∀ a, G.dist x a ≤ R+1 → Aligned p q e s a)
    (u : Site A d) (hu : G.dist x u.1 ≤ R) (v : Site A d) :
    (graph q).Adj (lift e s u) (lift e s v) ↔ (graph p).Adj u v := by
  have h₁ := he u.1 (by omega)
  have h₂ := hs u.1 (by omega)
  have inside : Inside q (lift e s u) (lift e s v) ↔ Inside p u v := by
    change (e u.1 = e v.1 ∧ u.2.2 ≠ v.2.2 ∧
      (s u.1 u.2.1 ≠ s v.1 v.2.1 ∨ ¬ Used q (lift e s u))) ↔ _
    rw [used_iff h₁ h₂, e.injective.eq_iff]
    unfold Inside
    by_cases h : u.1 = v.1
    · have eq : s u.1 = s v.1 := congrArg s h
      rw [eq,(s _).injective.ne_iff]
    · simp [h]
  have link : Link q (lift e s u) (lift e s v) ↔ Link p u v := by
    by_cases h : G.Adj u.1 v.1
    · have hv := (next_le x h).trans (Nat.succ_le_succ hu)
      change (Exit q (lift e s u) (e v.1) ∧ Exit q (lift e s v) (e u.1) ∧
        u.2.2 = v.2.2) ↔ _
      rw [exit_iff h₁ h₂,exit_iff (he _ hv) (hs _ hv)]
      rfl
    · exact ⟨fun l => (h ((h₁ _).mp l.adj)).elim,fun l => (h l.adj).elim⟩
  exact or_congr inside link

theorem projection (p : Ports G d) (hd : 3 ≤ d) (hg : G.Connected)
    (x y : Site A d) : G.dist x.1 y.1 ≤ (graph p).dist x y := by
  exact propagate (connected p hd hg) x (R := (graph p).dist x y)
    (fun u n => G.dist x.1 u.1 ≤ n) (by simp)
    (fun u v _ _ hu he => Or.elim he
      (fun i => by rw [← i.1]; exact Nat.le_succ_of_le hu)
      (fun l => (next_le _ l.adj).trans (Nat.succ_le_succ hu))) y le_rfl

theorem match_block [Fintype A] (hd : 3 ≤ d) (hg : G.Connected) (hh : H.Connected)
    (p : Ports G d) (q : Ports H d) {a b : A} (h : Match (R+2) G H a b) :
    ∃ f : Equiv.Perm (Fin d × Bool), ∀ j, Match R (graph p) (graph q) (a,j) (b,f j) := by
  obtain ⟨e,he,he'⟩ := extend (R := R+1) hg h
  obtain ⟨s,hs⟩ := align_ports p q he'
  refine ⟨Equiv.prodCongr (s a) (Equiv.refl _),?_⟩
  intro j
  have h₀ : lift e s (a,j) = (b,Equiv.prodCongr (s a) (Equiv.refl _) j) :=
    Prod.ext he rfl
  rw [← h₀]
  apply local_match (connected p hd hg) (connected q hd hh) (a,j) (lift e s).toEmbedding
  intro u hu z
  obtain ⟨v,rfl⟩ := (lift e s).surjective z
  change (graph q).Adj (lift e s u) (lift e s v) ↔
    ∃ w, (graph p).Adj u w ∧ lift e s w = lift e s v
  rw [adj_lift he' hs u ((projection p hd hg _ _).trans hu)]
  simp

theorem regular_deck [Fintype A] (hd : 3 ≤ d) (hg : G.Connected) (hh : H.Connected)
    (p : Ports G d) (q : Ports H d) (h : SameGraphDeck (R+2) G H) :
    SameGraphDeck R (graph p) (graph q) := by
  obtain ⟨e,he⟩ := h
  choose f hf using (fun a => match_block (R := R) hd hg hh p q (a := a) (b := e a) (he a))
  exact ⟨Equiv.prodShear e f,fun x => hf x.1 x.2⟩

end RootedBallCounts.Block
