import Rips.Pairing

namespace Rips.Lower
open Classical
noncomputable section
variable {X Y K I : Type} [Field K]

theorem delta_map (f : List X → K) (u : Y → X) (l : List Y) :
    delta (fun t => f (t.map u)) l = delta f (l.map u) := by
  induction l generalizing f with
  | nil => simp [delta]
  | cons x l ih =>
    simp only [delta,List.map_cons]
    rw [ih (fun t => f (u x::t))]

variable [MetricSpace X] [MetricSpace Y] {r : ℝ} {q : ℕ}

theorem small_map (u : X → Y) (hu : ∀ x y, dist (u x) (u y) ≤ dist x y)
    {l : List X} (h : small r l) : small r (l.map u) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact (hu a b).trans (h a ha b hb)

def Pairing.pull [LinearOrder X] [LinearOrder Y] (P : Pairing X K I q r) (u : Y → X) (v : X → Y)
    (hu : ∀ x y, dist (u x) (u y) ≤ dist x y) (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (inv : ∀ x, u (v x) = x) (hvlt : StrictMono v) : Pairing Y K I q r where
  co i l := P.co i (l.map u)
  closed i l hl hs := by
    rw [delta_map]
    exact P.closed i _ (by simpa using hl) (small_map u hu hs)
  test i := (P.test i).comp
    ({ toFun := fun f l => f (l.map v)
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : (List Y → K) →ₗ[K] (List X → K))
  support i f h := by
    apply P.support
    intro l hl hs ht
    exact h _ (by simpa using hl) (small_map v hv hs) (ht.map v fun _ _ e => hvlt e)
  kills i f := by
    change P.test i (fun l => delta f (l.map v)) = 0
    simp only [← delta_map]
    exact P.kills i _
  dual i j := by
    change P.test i (fun l => P.co j ((l.map v).map u)) = _
    simp only [List.map_map,show u ∘ v = id from funext inv,List.map_id_fun,id_eq,P.dual]

end
end Rips.Lower
