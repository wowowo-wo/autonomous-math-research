import Rips.Cochain
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

namespace Rips.Lower
variable {X Y K : Type} [Field K] (a b : X)

theorem prism_add (f g : List (X × Y) → K) (l : List Y) :
    prism a b (fun t => f t + g t) l = prism a b f l + prism a b g l := by
  induction l generalizing f g with
  | nil => simp [prism]
  | cons y ys ih =>
    simp only [prism]
    rw [ih (fun t => f ((a,y)::t)) (fun t => g ((a,y)::t))]
    abel

theorem prism_smul (c : K) (f : List (X × Y) → K) (l : List Y) :
    prism a b (fun t => c * f t) l = c * prism a b f l := by
  induction l generalizing f with
  | nil => simp [prism]
  | cons y ys ih =>
    simp only [prism]
    rw [ih (fun t => f ((a,y)::t)),mul_sub]

private theorem prism_sub (f g : List (X × Y) → K) (l : List Y) :
    prism a b (fun t => f t - g t) l = prism a b f l - prism a b g l := by
  have h := prism_add a b f (fun t => (-1:K) * g t) l
  rw [prism_smul a b (-1) g] at h
  simpa [sub_eq_add_neg] using h

theorem prism_delta (f : List (X × Y) → K) (l : List Y) :
    prism a b (delta f) l + delta (prism a b f) l =
      f (l.map (Prod.mk b)) - f (l.map (Prod.mk a)) := by
  induction l generalizing f with
  | nil => simp [prism,delta]
  | cons y ys ih =>
    let F := fun t => f ((a,y)::t)
    have e : (fun t => delta f ((a,y)::t)) = fun t => f t - delta F t := by
      funext t; rw [delta]
    have d : (fun t => prism a b f (y::t)) =
        fun t => F ((b,y)::t.map (Prod.mk b)) - prism a b F t := by
      funext t; rw [prism]
    have ds (u v : List Y → K) (l : List Y) :
        delta (fun t => u t - v t) l = delta u l - delta v l := by
      induction l generalizing u v with
      | nil => simp [delta]
      | cons z zs h =>
        simp only [delta]
        rw [h (fun t => u (z::t)) (fun t => v (z::t))]
        abel
    have dm (u : List (X × Y) → K) (l : List Y) :
        delta u (l.map (Prod.mk b)) = delta (fun t => u (t.map (Prod.mk b))) l := by
      induction l generalizing u with
      | nil => simp [delta]
      | cons z zs h =>
        rw [List.map_cons,delta,delta]
        rw [h]; rfl
    rw [prism,e,prism_sub,delta.eq_2 (prism a b f),d,ds,List.map_cons,List.map_cons,
      delta,delta,dm (fun t => F ((b,y)::t))]
    have h := ih F
    unfold F at *
    linear_combination h

private theorem prism_head (f : List (X × Y) → K) (l : List Y)
    (h : ∀ y t, f ((a,y)::t) = 0) : prism a b f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons y ys ih =>
    rw [prism,h,ih (fun t => f ((a,y)::t)) (fun _ _ => h _ _),sub_zero]

theorem prism_cup (p : X → X → K) (h : ∀ x, p x x = 0)
    (f : List Y → K) (l : List Y) (hl : l ≠ []) :
    prism a b (cup p f) l = p a b * f l := by
  cases l with
  | nil => contradiction
  | cons y ys =>
    rw [prism,prism_head a b _ ys (by intro z t; simp [cup,h])]
    simp [cup,List.map_map,Function.comp_def]

private theorem prism_support (f : List (X × Y) → K) (l : List Y)
    (h : ∀ t, t.length = l.length+1 →
      (∀ p ∈ t, (p.1 = a ∨ p.1 = b) ∧ p.2 ∈ l) → f t = 0) : prism a b f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons y ys ih =>
    rw [prism,h _ (by simp),ih (fun t => f ((a,y)::t)),sub_zero]
    · intro t ht e
      apply h _ (by simp [ht])
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp
      exact ⟨(e p hp).1,List.mem_cons_of_mem _ (e p hp).2⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
      exact ⟨Or.inr rfl,List.mem_cons_of_mem _ hz⟩

theorem prism_zero [MetricSpace X] [MetricSpace Y] (f : List (X × Y) → K) (l : List Y)
    (hab : dist a b ≤ 1) (hl : small 1 l)
    (h : ∀ t, t.length = l.length+1 → small 1 t → f t = 0) : prism a b f l = 0 := by
  apply prism_support
  intro t ht e
  apply h t ht
  intro x hx y hy
  rw [Prod.dist_eq]
  refine max_le ?_ (hl _ (e x hx).2 _ (e y hy).2)
  rcases (e x hx).1 with ex|ex <;> rcases (e y hy).1 with ey|ey <;>
    simp [ex,ey,hab,dist_comm b a]

end Rips.Lower
