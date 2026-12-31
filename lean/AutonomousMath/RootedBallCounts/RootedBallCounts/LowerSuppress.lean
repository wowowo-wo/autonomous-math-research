import RootedBallCounts.LowerPaths
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Suppression of degree-two vertices recovers the uncolored cubic core. -/

namespace RootedBallCounts.Core
open SimpleGraph
open scoped Classical

variable {A : Type} (P : Core A) {h : ℕ}

private def previous (a : A) (c : Color) (i : Fin (h+1)) : Site A h :=
  if i.val = 0 then hub h a else (a,some (c,⟨i.val-1,by omega⟩))

private def after (a : A) (c : Color) (i : Fin (h+1)) : Site A h :=
  if u : i.val < h then (a,some (c,⟨i.val+1,by omega⟩)) else (P.next a c,tip h c)

private theorem choices (a : A) (c : Color) (i : Fin (h+1)) (y : Site A h)
    (he : (P.stretched h).Adj (a,some (c,i)) y) :
    y = previous a c i ∨ y = P.after a c i := by
  rcases he with ⟨e,hi⟩|⟨b,hb,hy,e⟩
  · obtain ⟨z,y⟩ := y
    change a = z at e
    subst z
    rcases y with _|⟨b,j⟩
    · exact Or.inl (by simp [previous, show i.val = 0 from hi,hub])
    · change c = b ∧ (i.val+1 = j.val ∨ j.val+1 = i.val) at hi
      obtain ⟨rfl,hij|hij⟩ := hi
      · right
        unfold after
        split
        · exact Prod.ext rfl (congrArg some (Prod.ext rfl (Fin.ext hij.symm)))
        · omega
      · left
        unfold previous
        split
        · omega
        · have e : j = (⟨i.val-1,by omega⟩ : Fin (h+1)) := Fin.ext (by simp only; omega)
          rw [e]
  · have hh : (c,i) = (b,Fin.last h) := Option.some.inj hb
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    right
    unfold after
    split
    · rename_i hh'
      simp at hh'
    · exact Prod.ext e hy

variable [Fintype A]

theorem arm_degree (a : A) (c : Color) (i : Fin (h+1)) :
    (P.stretched h).degree (a,some (c,i)) ≤ 2 := by
  rw [← card_neighborSet_eq_degree]
  let f : (P.stretched h).neighborSet (a,some (c,i)) → Bool :=
    fun y => decide (y.val = previous a c i)
  have hf : Function.Injective f := by
    intro y z e
    have hy := P.choices a c i y.val y.property
    have hz := P.choices a c i z.val z.property
    apply Subtype.ext
    simp only [f,decide_eq_decide] at e
    grind
  simpa using Fintype.card_le_of_injective f hf

theorem hub_degree (a : A) (h : ℕ) :
    (P.stretched h).degree (hub h a) = 3 := by
  rw [← card_neighborSet_eq_degree]
  let f : Color → (P.stretched h).neighborSet (hub h a) :=
    fun c => ⟨(a,start h c),Or.inl ⟨rfl,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c e
      exact (Prod.mk.inj (Option.some.inj (Prod.mk.inj (congrArg Subtype.val e)).2)).1
    · rintro ⟨⟨x,_|⟨c,i⟩⟩,he⟩
      · rcases he with ⟨_,hi⟩|⟨_,he,_⟩ <;> contradiction
      · rcases he with ⟨ha,hi⟩|⟨_,he,_⟩
        · have h₁ : a = x := ha
          have h₂ : i = 0 := Fin.ext hi
          subst x i
          exact ⟨c,rfl⟩
        · contradiction
  rw [← Fintype.card_congr (Equiv.ofBijective f hf)]
  exact Fintype.card_fin _

theorem degree_bound (x : Site A h) : (P.stretched h).degree x ≤ 3 := by
  rcases x with ⟨a,_|⟨c,i⟩⟩
  · exact (P.hub_degree a h).le
  · exact (P.arm_degree _ _ _).trans (by decide)

theorem degree_three (x : Site A h) (hx : (P.stretched h).degree x = 3) :
    hub h x.1 = x := by
  rcases x with ⟨a,_|⟨c,i⟩⟩
  · rfl
  · have := P.arm_degree a c i
    omega

def bare : SimpleGraph A where
  Adj a b := ∃ c, b = P.next a c
  symm := by
    constructor
    rintro a b ⟨c,rfl⟩
    exact ⟨c,(P.back a c).symm⟩
  loopless := by
    constructor
    rintro a ⟨c,e⟩
    exact P.moves a c e.symm

variable {P} {Q : Core A}

theorem hub_image (e : P.stretched h ≃g Q.stretched h) (a : A) :
    hub h (e (hub h a)).1 = e (hub h a) :=
  Q.degree_three _ ((e.degree_eq _).trans (P.hub_degree a h))

theorem recover [Nonempty A] (hp : P.Joined) (hq : Q.Joined)
    (e : P.stretched h ≃g Q.stretched h) : Nonempty (P.bare ≃g Q.bare) := by
  let f : A ≃ A :=
    { toFun := fun a => (e (hub h a)).1
      invFun := fun a => (e.symm (hub h a)).1
      left_inv := fun a => by dsimp only; rw [hub_image e,RelIso.symm_apply_apply]; rfl
      right_inv := fun a => by dsimp only; rw [hub_image e.symm,RelIso.apply_symm_apply]; rfl }
  refine ⟨⟨f,?_⟩⟩
  intro a b
  change (∃ c, f b = Q.next (f a) c) ↔ (∃ c, b = P.next a c)
  rw [edge_iff hq _ _ h,edge_iff hp _ _ h,f.injective.ne_iff,
    show hub h (f a) = e (hub h a) from hub_image e a,
    show hub h (f b) = e (hub h b) from hub_image e b,e.dist_eq]

end RootedBallCounts.Core
