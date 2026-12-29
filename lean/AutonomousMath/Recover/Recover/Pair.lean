import Recover.Scan

/-! # Sampling one test at an unmeasured pair -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {U S T : Domain X} {P : Goal X} {D : ℕ}
variable {k : Account U P D} {A : Table X} {x y : X} {N : X → Finset X}

def pairTest (N : X → Finset X) (x y : X) := insert (x,y) (scan N x y)

def pairSave (A d : Table X) (N : X → Finset X) (x y : X) (D : ℕ) (q : X × X) : ℝ :=
  if Hit N A d x y then reward (100*D) (A q.1 q.2 ≠ d q.1 q.2) else 4

omit [Fintype X] in
theorem pair_avg (a : ∀ z, (N z).card ≤ D) (hd : 0 < D) (x y : X) (d : Table X) :
    ((pairTest N x y).card:ℝ) * 2 ≤ ∑ q ∈ pairTest N x y, pairSave A d N x y D q := by
  unfold pairSave
  by_cases h : Hit N A d x y
  · simp only [h, ↓reduceIte]
    obtain ⟨q,hq,hq'⟩ := hit_scan h
    have r := single_le_sum (f := fun p : X × X =>
        reward (100*D) (A p.1 p.2 ≠ d p.1 p.2))
      (s := pairTest N x y) (fun _ _ => reward_nn (by positivity) _)
      (show q ∈ pairTest N x y from mem_insert_of_mem hq)
    rw [reward,ite_eq_left hq'] at r
    have t : (pairTest N x y).card ≤ 2*D + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (scan_size a x y) _)
    refine le_trans ?_ r
    exact_mod_cast (show (pairTest N x y).card * 2 ≤ 100 * D by omega)
  simp only [h, ↓reduceIte, sum_const, nsmul_eq_mul]
  gcongr
  norm_num

theorem Phase.pair_case (s : Phase k S A) (b : ∀ z, (N z).card ≤ D)
    (a : ¬ Known S x y) (c : Charge N A S x y) : Plan P S (k.bill S) := by
  have h : Plan P S (fun d => k.bill S d + 2 - 2) := by
    refine Plan.lottery (pairTest N x y) ⟨(x,y),mem_insert_self ..⟩ 2
      (fun q d => pairSave A d N x y D q) (fun _ => 2) ?_
      (fun d _ => pair_avg b k.hd x y d)
    intro q _
    refine .query x y fun d _ => .query q.1 q.2 fun e _ => ?_
    let T := ask (ask S x y d) q.1 q.2 e
    have t : T ⊆ S := ask_sub.trans ask_sub
    have kt : Known T x y := known_ask.mono ask_sub
    refine (s.go T t (unknown_lt t a kt)).mono ?_
    intro f hf
    unfold pairSave
    split
    next =>
      unfold reward
      split
      next m => linarith [s.miss t hf known_ask m]
      next => linarith [s.save t hf]
    next r => linarith [k.from_token s.sub t hf a kt (s.charge c (t hf) r)]
  simpa using h

end
end Recover
