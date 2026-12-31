import RootedBallCounts.LowerBlock
import RootedBallCounts.LowerLocal

/-! Extend a rooted ball isomorphism to a bijection of all vertices.
At the inner vertices choose permutations of ports respecting all incident
edges. No compatibility condition is needed at distant vertices. -/

namespace RootedBallCounts.Block
open SimpleGraph Patch
open scoped Classical

variable {A : Type} {G H : SimpleGraph A} {d R : ℕ}

def Agrees (G H : SimpleGraph A) (x : A) (r : ℕ) (e : Equiv.Perm A) :=
  ∀ u, G.dist x u ≤ r → ∀ v, H.Adj (e u) (e v) ↔ G.Adj u v

theorem extend [Fintype A] (hg : G.Connected) {x y : A} (h : Match (R+1) G H x y) :
    ∃ e : Equiv.Perm A, e x = y ∧ Agrees G H x R e := by
  obtain ⟨f,hf⟩ := h
  let e := f.toEquiv.extendSubtype
  have center : e x = y := by
    have ex := f.toEquiv.extendSubtype_apply_of_mem x (show G.dist x x ≤ R+1 by simp)
    exact ex.trans (congrArg Subtype.val hf)
  have inside (u) (hu : G.dist x u ≤ R+1) (v) (hv : G.dist x v ≤ R+1) :
      H.Adj (e u) (e v) ↔ G.Adj u v := by
    unfold e
    rw [f.toEquiv.extendSubtype_apply_of_mem u hu,f.toEquiv.extendSubtype_apply_of_mem v hv]
    exact f.map_adj_iff (v := ⟨u,hu⟩) (w := ⟨v,hv⟩)
  refine ⟨e,center,?_⟩
  intro u hu v
  by_cases hv : G.dist x v ≤ R+1
  · exact inside u (by omega) v hv
  have hnear : H.dist y (e u) ≤ R := by
    have aux := propagate hg x
      (fun z n => G.dist x z ≤ n ∧ H.dist y (e z) ≤ n)
      (by simp [center]) (by
        rintro a b n hn ⟨ha,hb⟩ he
        have hd := next_le x he
        have h' := (inside a (by omega) b (by omega)).mpr he
        have ht := next_le y h'
        omega) u hu
    exact aux.2.trans hu
  have hv' : ¬ H.dist y (e v) ≤ R+1 := f.toEquiv.extendSubtype_not_mem v hv
  exact ⟨fun he => (hv' ((next_le y he).trans (Nat.succ_le_succ hnear))).elim,
    fun he => (hv ((next_le x he).trans (Nat.succ_le_succ hu))).elim⟩

variable {x : A} {e : Equiv.Perm A} (p : Ports G d) (q : Ports H d)

def Aligned (e : Equiv.Perm A) (s : A → Equiv.Perm (Fin d)) (a : A) :=
  ∀ b (h : G.Adj a b), ∃ h' : H.Adj (e a) (e b),
    s a (p a ⟨b,h⟩) = q (e a) ⟨e b,h'⟩

theorem align_ports [Fintype A] (he : Agrees G H x R e) :
    ∃ s, ∀ a, G.dist x a ≤ R → Aligned p q e s a := by
  have local_perm (a) : ∃ u : Equiv.Perm (Fin d), G.dist x a ≤ R →
      ∀ b (h : G.Adj a b), ∃ h' : H.Adj (e a) (e b),
        u (p a ⟨b,h⟩) = q (e a) ⟨e b,h'⟩ := by
    by_cases ha : G.dist x a ≤ R
    · let l : G.neighborSet a → Fin d :=
        fun b => q (e a) ⟨e b.val,(he a ha _).mpr b.property⟩
      have hl : Function.Injective l := by
        intro b c hb
        have hh := (q (e a)).injective hb
        exact Subtype.ext (e.injective (congrArg Subtype.val hh))
      obtain ⟨u,hu⟩ := Equiv.Perm.exists_extending_pair (p a) l (p a).injective hl
      exact ⟨u,fun _ b h => ⟨(he a ha b).mpr h,hu ⟨b,h⟩⟩⟩
    · exact ⟨Equiv.refl _,fun h => (ha h).elim⟩
  choose s hs using local_perm
  exact ⟨s,hs⟩

def lift (e : Equiv.Perm A) (s : A → Equiv.Perm (Fin d)) : Equiv.Perm (Site A d) :=
  Equiv.prodShear e fun x => Equiv.prodCongr (s x) (Equiv.refl _)

variable {p q} {s : A → Equiv.Perm (Fin d)}

theorem exit_iff {u : Site A d} (he : ∀ v, H.Adj (e u.1) (e v) ↔ G.Adj u.1 v)
    (hs : Aligned p q e s u.1) (v : A) :
    Exit q (lift e s u) (e v) ↔ Exit p u v := by
  constructor
  · rintro ⟨h,hq⟩
    have ha := (he v).mp h
    obtain ⟨h',hu⟩ := hs v ha
    exact ⟨ha,(s u.1).injective (hu.trans hq)⟩
  · rintro ⟨h,hp⟩
    obtain ⟨h',hu⟩ := hs v h
    exact ⟨h',hu.symm.trans (congrArg (s _) hp)⟩

theorem used_iff {u : Site A d} (he : ∀ v, H.Adj (e u.1) (e v) ↔ G.Adj u.1 v)
    (hs : Aligned p q e s u.1) :
    Used q (lift e s u) ↔ Used p u := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨v,rfl⟩ := e.surjective y
    exact ⟨v,(exit_iff he hs v).mp hy⟩
  · rintro ⟨v,hv⟩
    exact ⟨e v,(exit_iff he hs v).mpr hv⟩

end RootedBallCounts.Block
