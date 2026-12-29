import SumRank.Extremal

/-! # Fixed-order assignment tests pass to the whole injective hull -/


namespace SumRank
noncomputable section
open Finset Equiv

namespace Hull
variable {X : Type*} [Nonempty X] {d : X → X → ℝ}

theorem almost (m : Levels.Metric d) (p q : Point d) {e : ℝ} (pos : 0 < e) :
    ∃ u : X × X, p.val u.1 + gap p q + q.val u.2 ≤ d u.1 u.2 + e := by
  obtain ⟨_,⟨u,rfl⟩,h,_⟩ := (achieved m p q).exists_between (sub_lt_self _ pos)
  exact ⟨u,by unfold signed at h; linarith⟩

theorem lists {n : ℕ} {B : ℝ} (m : Levels.Metric d) :
    Lists (@gap X d) n B ↔ Lists d n B := by
  constructor
  · intro l a b g
    apply l (embed m ∘ a) (embed m ∘ b)
    simpa only [Function.comp_apply,isometry m] using g
  intro l a b g
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨p,hp,_⟩ := l.assignment (fun _ => x) (fun _ => x)
  let C (i j : Fin n) := gap (a i) (b j)
  obtain ⟨q,hq,_,opt⟩ := best C p hp
  have worse := g q hq
  apply worse.not_ge
  apply le_of_forall_pos_le_add
  intro ε pos
  let e := ε/((n:ℝ)+1)
  have ep : 0 < e := by unfold e; positivity
  have cost : (n:ℝ)*e ≤ ε := by
    have k : (n:ℝ)+1 ≠ 0 := by positivity
    have z : e*((n:ℝ)+1) = ε := div_mul_cancel₀ _ k
    linarith
  choose u hu using fun i => almost m (a i) (b i) ep
  obtain ⟨r,hr,s⟩ := l.assignment (fun i => (u i).1) (fun i => (u i).2)
  have diag := sum_le_sum (s := univ) (fun i _ => hu i)
  have off := sum_le_sum (s := univ)
    (fun i _ => estimate m (a i) (b (r i)) (u i).1 (u (r i)).2)
  have re := Equiv.sum_comp r (fun i => (b i).val (u i).2)
  have mx := opt r hr
  simp only [score,C] at mx
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at diag off
  linarith only [diag,off,re,mx,s,cost]

theorem same_errors (m : Levels.Metric d) : errors (@gap X d) = errors d := by
  ext B
  simp only [errors,Set.mem_ofPred_eq,lists m]

end Hull

end
end SumRank
