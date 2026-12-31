import RootedBallCounts.LowerBlock

/-! Internal edges have a five-step detour. External links cannot have one
with the specified exclusions. Shorter detours may repeat a middle edge. -/

namespace RootedBallCounts.Block
open SimpleGraph
variable {A : Type} {G : SimpleGraph A} {d : ℕ}
variable {p : Ports G d} {x y u v w z : Site A d}

def Short (G : SimpleGraph A) (x y : A) : Prop :=
  G.Adj x y ∧ ∃ u v w z, G.Adj x u ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w z ∧ G.Adj z y ∧
    u ≠ y ∧ v ≠ x ∧ z ≠ x

private theorem color_eq {a b c : Bool} (h : a ≠ c) (h' : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem conflict (h : Link p x y) (hu : Inside p x u) (hv : Link p u v)
    (e : v.1 = y.1) : False := by
  have hh : Exit p u y.1 := e ▸ hv.1
  exact hu.cannot ⟨_,h.1⟩ (h.1.index hh hu.1)

theorem Link.not_short (h : Link p x y) : ¬ Short (graph p) x y := by
  rintro ⟨_,u,v,w,z,h₁,h₂,h₃,h₄,h₅,hu,hv,hz⟩
  have hx : Inside p x u := Or.resolve_right h₁ (fun e => hu (Link.unique e h))
  have hy : Inside p y z := Or.resolve_right h₅.symm (fun e => hz (Link.unique e h.flip))
  have hs : u.2.2 = z.2.2 := color_eq hx.2.1.symm (h.2.2.symm ▸ hy.2.1.symm)
  rcases h₂ with h₂|h₂
  · have he : v.2.2 = x.2.2 := color_eq h₂.2.1.symm hx.2.1
    have hb : v.1 = x.1 := h₂.1.symm.trans hx.1.symm
    rcases h₃ with h₃|h₃
    · have hws : w.2.2 = z.2.2 := (color_eq h₃.2.1.symm h₂.2.1).trans hs
      have h₆ : Link p w z := Or.resolve_left h₄ (fun i => i.2.1 hws)
      exact conflict h.flip hy h₆.flip (h₃.1.symm.trans hb)
    · have hw : Inside p w z := Or.resolve_right h₄
        (fun i => h₂.2.1 (hs.trans (h₃.2.2.trans i.2.2).symm))
      have hlink : Exit p v y.1 := by rw [hy.1,← hw.1]; exact h₃.1
      exact hv (Prod.ext hb (Prod.ext (hlink.index h.1 hb) he))
  · rcases h₃ with h₃|h₃
    · have hws : w.2.2 ≠ z.2.2 :=
        fun e => h₃.2.1 (h₂.2.2.symm.trans (hs.trans e.symm))
      have hw : Inside p w z := Or.resolve_right h₄ (fun i => hws i.2.2)
      exact conflict h hx h₂ (h₃.1.trans (hw.1.trans hy.1.symm))
    · have e : u = w := h₂.flip.unique h₃
      subst w
      have h₆ : Link p u z := Or.resolve_left h₄ (fun i => i.2.1 hs)
      exact conflict h hx h₆ hy.1.symm

theorem Inside.short (hd : 3 ≤ d) (h : Inside p x y) : Short (graph p) x y := by
  rcases x with ⟨a,i,s⟩
  rcases y with ⟨b,j,t⟩
  have e : a = b := h.1
  subst b
  have hs : s ≠ t := h.2.1
  obtain ⟨k,hk,hl⟩ := three hd i j
  refine ⟨Or.inl h,?_⟩
  by_cases he : i = j
  · subst j
    obtain ⟨l,hu,hv⟩ := three hd i k
    refine ⟨(a,k,t),(a,l,s),(a,k,t),(a,l,s),
      Or.inl ⟨rfl,hs,Or.inl hk.symm⟩,Or.inl ⟨rfl,hs.symm,Or.inl hv.symm⟩,
      Or.inl ⟨rfl,hs,Or.inl hv⟩,Or.inl ⟨rfl,hs.symm,Or.inl hv.symm⟩,
      Or.inl ⟨rfl,hs,Or.inl hu⟩,?_,?_,?_⟩ <;> simp [hk,hu]
  · refine ⟨(a,k,t),(a,j,s),(a,i,t),(a,k,s),
      Or.inl ⟨rfl,hs,Or.inl hk.symm⟩,Or.inl ⟨rfl,hs.symm,Or.inl hl⟩,
      Or.inl ⟨rfl,hs,Or.inl (Ne.symm he)⟩,Or.inl ⟨rfl,hs.symm,Or.inl hk.symm⟩,
      Or.inl ⟨rfl,hs,Or.inl hl⟩,?_,?_,?_⟩ <;> simp [hl,Ne.symm he,hk]

theorem short_iff (hd : 3 ≤ d) : Short (graph p) x y ↔ Inside p x y := by
  exact ⟨fun h => Or.resolve_right h.1 (fun e => Link.not_short e h),Inside.short hd⟩

end RootedBallCounts.Block
