import Rips.Cross
import Rips.PeriodGraph

namespace Rips.Lower

theorem powers (n d s : ℕ) (hs : 1 ≤ s) (hn : 2*(4*(d+1)+1)^(6*s) < n)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ (X I : Type) (_ : Fintype X) (_ : Fintype I) (_ : MetricSpace X) (_ : LinearOrder X),
      Fintype.card X = n^q ∧ Fintype.card I = (d*n)^q ∧
      ∀ (K : Type) [Field K], Nonempty (Pairing X K I q (2*(s:ℝ))) := by
  obtain ⟨met,h⟩ := uniform_graph n d s hs hn
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hq' : q = 0
    · subst q
      exact ⟨Fin n,Fin (d*n),inferInstance,inferInstance,met,inferInstance,by simp,by simp,
        fun K _ => ⟨(Classical.choice (h K)).base (by have : (1:ℝ) ≤ s := (by exact_mod_cast hs); linarith)⟩⟩
    obtain ⟨X,I,fx,fi,mx,ox,hx,hi,P⟩ := ih (by omega)
    refine ⟨Fin n × X,Fin (d*n) × I,inferInstance,inferInstance,inferInstance,lexOrder _ _,?_,?_,?_⟩
    · simp [hx,pow_succ',Fintype.card_prod]
    · simp [hi,pow_succ',Fintype.card_prod]
    intro K inst
    exact ⟨cross (Classical.choice (h K)) (Classical.choice (P K)) (by have : (1:ℝ) ≤ s := (by exact_mod_cast hs); linarith)⟩

end Rips.Lower
