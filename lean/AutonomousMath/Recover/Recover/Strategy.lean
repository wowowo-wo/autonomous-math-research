import Recover.Protocol
import Recover.Upper

/-! # A single exact strategy over the real numbers -/
namespace Recover
open Finset Protocol
open scoped Classical
variable {X : Type} {S : Domain X} {b : Bill X}

theorem Plan.to_protocol (h : Plan (fun S => S.Subsingleton) S b)
    (F : Finset (X × X)) (t : Transcript S F) : ∃ p : Protocol X, p.Runs S b F := by
  induction h generalizing F with
  | empty h => exact ⟨.output 0,fun d hd => (h ⟨d,hd⟩).elim⟩
  | @done S b h nonneg =>
    by_cases ne : S.Nonempty
    case neg => exact ⟨.output 0,fun d hd => (ne ⟨d,hd⟩).elim⟩
    obtain ⟨a,ha⟩ := ne
    refine ⟨.output a, ?_⟩
    intro d hd
    rw [valid,expected]
    exact ⟨⟨h ha hd, fun e he ag => h (t.entire d hd e he ag) hd⟩,nonneg d hd⟩
  | query x y _ ih => exact query_step t ih
  | coin r lo hi _ _ avg l m =>
    obtain ⟨p,hp⟩ := l _ t
    obtain ⟨q,hq⟩ := m _ t
    refine ⟨.coin r lo hi p q, ?_⟩
    intro d hd
    rw [valid,expected]
    exact ⟨⟨(hp d hd).1,(hq d hd).1⟩,
      (add_le_add (mul_le_mul_of_nonneg_left (hp d hd).2 lo)
      (mul_le_mul_of_nonneg_left (hq d hd).2 (sub_nonneg.mpr hi))).trans (avg d hd)⟩
  | @uniform S b I s ne a _ avg ih =>
    have each (i : I) : ∃ p : Protocol X, i ∈ s → p.Runs S (a i) F := by
      by_cases hi : i ∈ s
      · obtain ⟨p,hp⟩ := ih i hi F t
        exact ⟨p,fun _ => hp⟩
      exact ⟨.output 0,fun h => (hi h).elim⟩
    choose f go using each
    refine ⟨.draw s ne f, ?_⟩
    intro d hd
    rw [valid,expected]
    refine ⟨fun i hi => (go i hi d hd).1, ?_⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ne)),mul_comm]
    exact (sum_le_sum (fun i hi => (go i hi d hd).2)).trans (avg d hd)
  | mono _ le ih =>
    obtain ⟨p,hp⟩ := ih _ t
    exact ⟨p,fun d hd => ⟨(hp d hd).1, (hp d hd).2.trans (le d hd)⟩⟩

/-- The expected number of exact measurements is instance-dependent.
The output and the certificate are correct on every random branch. -/
theorem certified [Fintype X] (hn : 2 ≤ Fintype.card X) :
    ∃ p : Protocol X, ∀ d : Table X, Metric d →
      p.valid d ∅ ∧ p.expected d ≤ min ((Fintype.card X:ℝ)^2)
        (160000000000 * Real.sqrt ((Fintype.card X:ℝ)*edges d*size d)) :=
  (reconstruction hn).to_protocol ∅
    ⟨fun _ h => h,fun _ h => (notMem_empty _ h).elim,fun _ _ _ he _ => he⟩

end Recover
