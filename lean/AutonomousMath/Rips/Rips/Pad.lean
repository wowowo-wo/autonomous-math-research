import Rips.Pull
import Rips.Powers
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Sum.Order

namespace Rips.Lower
open Classical

theorem pad (X : Type) [MetricSpace X] (x : X) (m : ℕ) :
    ∃ (_ : MetricSpace (X ⊕ Fin m)) (u : X ⊕ Fin m → X),
      (∀ a b, dist (u a) (u b) ≤ dist a b) ∧
      (∀ a b : X, dist (Sum.inl a : X ⊕ Fin m) (Sum.inl b) ≤ dist a b) ∧
      ∀ a, u (Sum.inl a) = a := by
  let f : X ⊕ Fin m → X × ℝ := Sum.elim (fun a => (a,0)) (fun i => (x,(i.val:ℝ)+1))
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) eq
    · exact congrArg _ (congrArg Prod.fst eq)
    · have e : (0:ℝ) = (b.val:ℝ)+1 := congrArg Prod.snd eq
      exact False.elim ((by positivity : (0:ℝ) < b.val+1).ne e)
    · have e : (0:ℝ) = (a.val:ℝ)+1 := congrArg Prod.snd eq.symm
      exact False.elim ((by positivity : (0:ℝ) < a.val+1).ne e)
    have e : (a.val:ℝ)+1 = (b.val:ℝ)+1 := congrArg Prod.snd eq
    exact congrArg _ (Fin.ext (by exact_mod_cast add_right_cancel e))
  refine ⟨MetricSpace.induced f inj inferInstance,fun a => (f a).1,?_,?_,fun _ => rfl⟩
  · intro a b
    exact le_max_left _ _
  intro a b
  change max (dist a b) (dist (0:ℝ) 0) ≤ dist a b
  simp

theorem padded (n d s : ℕ) (hs : 1 ≤ s) (hn : 2*(4*(d+1)+1)^(6*s) < n)
    (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (hN : n^q ≤ N) :
    ∃ (X I : Type) (_ : Fintype X) (_ : Fintype I) (_ : MetricSpace X) (_ : LinearOrder X),
      Fintype.card X = N ∧ Fintype.card I = (d*n)^q ∧
      ∀ (K : Type) [Field K], Nonempty (Pairing X K I q (2*(s:ℝ))) := by
  obtain ⟨X,I,fx,fi,mx,ox,hx,hi,P⟩ := powers n d s hs hn q hq
  have pos : 0 < n := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by rw [hx]; positivity)
  obtain ⟨met,u,hu,hv,inv⟩ := pad X x (N - n^q)
  let ord : LinearOrder (X ⊕ Fin (N-n^q)) := LinearOrder.lift' toLex toLex.injective
  refine ⟨X ⊕ Fin (N-n^q),I,inferInstance,fi,met,ord,?_,hi,?_⟩
  · rw [Fintype.card_sum,hx,Fintype.card_fin]
    omega
  intro K inst
  exact ⟨(Classical.choice (P K)).pull u Sum.inl hu hv inv
    (fun _ _ e => Sum.Lex.inl_lt_inl_iff.mpr e)⟩

end Rips.Lower
