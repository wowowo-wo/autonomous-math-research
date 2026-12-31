import Rips.Pairing
import Mathlib.Tactic.Ring

namespace Rips.Lower
variable {X Y K I J : Type} [Field K]

theorem delta_snd (c : K) (f : List Y → K) (l : List (X × Y)) :
    delta (fun t => c * f (t.map Prod.snd)) l = c * delta f (l.map Prod.snd) := by
  induction l generalizing f with
  | nil => simp [delta]
  | cons x xs ih =>
    simp only [delta,List.map_cons]
    rw [ih (fun t => f (x.2::t)),mul_sub]

theorem cup_delta (p : X → X → K) (f : List Y → K) (x y z : X × Y) (l : List (X × Y))
    (h : p x.1 y.1 + p y.1 z.1 = p x.1 z.1)
    (c : delta f ((y::z::l).map Prod.snd) = 0) :
    delta (cup p f) (x::y::z::l) = 0 := by
  rw [delta,delta]
  simp only [cup]
  rw [delta_snd (p x.1 y.1) (fun t => f (y.2::t))]
  rw [List.map_cons,delta] at c
  rw [← sub_eq_zero.mp c,← h]
  simp only [List.map_cons]
  ring

variable [MetricSpace X] [MetricSpace Y] {r : ℝ} {q : ℕ}

theorem cup_closed [LinearOrder Y] (P : Periods X K I r) (Q : Pairing Y K J q r)
    (i : I) (j : J) (l : List (X × Y)) (hl : l.length = q+1+2)
    (h : small r l) : delta (cup (P.p i) (Q.co j)) l = 0 := by
  match l with
  | x::y::z::t =>
    apply cup_delta
    · apply P.add
      · exact (le_max_left _ _).trans (h x (by simp) y (by simp))
      · exact (le_max_left _ _).trans (h y (by simp) z (by simp))
      · exact (le_max_left _ _).trans (h x (by simp) z (by simp))
    apply Q.closed
    · simp only [List.length_cons,List.length_map] at *
      omega
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact (le_max_right _ _).trans (h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
  | [] | [_] | [_,_] => simp at hl

end Rips.Lower
