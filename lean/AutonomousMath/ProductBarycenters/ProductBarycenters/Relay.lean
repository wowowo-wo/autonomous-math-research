import ProductBarycenters.Joint

namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

/-- Prescribe the output and one real coordinate at a single input. -/
def Relay (d : X → X → ℝ) :=
  ∀ (μ : Law X) (x : X) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    (∀ z, d x z + b ≤ μ.avg (fun u => d u z) + a) →
    ∃ (f : Law X → ℝ → X) (g : Law X → ℝ → ℝ),
      (∀ z, f (atom z) 0 = z ∧ g (atom z) 0 = 0) ∧
      f μ a = x ∧ g μ a = b ∧
      ∀ α β t s, d (f α t) (f β s) + |g α t - g β s| ≤ W d α β + |t-s|

theorem relay_of_injective (hd : Space d) (hi : Injective d) : Relay d := by
  intro μ x a b ha hb h
  let q := addDist (W d) (fun r s : ℝ => |r-s|)
  have hq : Space q := (W_space hd).add ⟨fun t => by simp,abs_sub_comm,abs_sub_le⟩
  let i := fun z : X => (atom z,(0:ℝ))
  have hi' : ∀ z w, q (i z) (i w) = d z w := by simp [i,q,addDist,W_pure hd]
  have hs (z) : b + d x z ≤ q (μ,a) (i z) := by
    simpa [q,i,addDist,W_atom hd,abs_of_nonneg ha,add_comm] using h z
  obtain ⟨f,hf,hz,hl⟩ := collapse hq hd hi i hi' (μ,a) x hb hs
  refine ⟨fun α t => f (α,t),fun α t => max 0 (b-q (μ,a) (α,t)),?_,hf,?_,
    fun α β t s => hl (α,t) (β,s)⟩
  · intro z
    exact ⟨hz z,max_eq_left (sub_nonpos.mpr ((le_add_of_nonneg_right (hd.nn x z)).trans (hs z)))⟩
  simp [hq.self,hb]

theorem relay_chain (hd : Space d) (he : Space e) (rx : Relay d) (ry : Relay e)
    (μ : Law (X × Y)) (x : X) (y : Y) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : ∀ z, d x z + c ≤ (μ.push Prod.fst).avg (fun u => d u z) + a)
    (hy : ∀ z, e y z + b ≤ (μ.push Prod.snd).avg (fun u => e u z) + c) :
    ∃ (f : Law (X × Y) → ℝ → X × Y) (g : Law (X × Y) → ℝ → ℝ),
      (∀ z, f (atom z) 0 = z ∧ g (atom z) 0 = 0) ∧
      f μ a = (x,y) ∧ g μ a = b ∧
      ∀ α β t s, addDist d e (f α t) (f β s) + |g α t - g β s| ≤
        W (addDist d e) α β + |t-s| := by
  obtain ⟨u,p,h1,hu,hp,hx'⟩ := rx _ x a c ha hc hx
  obtain ⟨v,q,h2,hv,hq,hy'⟩ := ry _ y c b hc hb hy
  refine ⟨fun ν t => (u (ν.push Prod.fst) t,v (ν.push Prod.snd) (p (ν.push Prod.fst) t)),
    fun ν t => q (ν.push Prod.snd) (p (ν.push Prod.fst) t),?_,?_,?_,?_⟩
  · intro z
    simp [fun w => (h1 w).1,fun w => (h1 w).2,fun w => (h2 w).1,fun w => (h2 w).2]
  · simp [hu,hp,hv]
  · simp [hp,hq]
  intro α β t s
  simp only [addDist]
  have k := W_joint hd he α β
  linarith [hx' (α.push Prod.fst) (β.push Prod.fst) t s,
    hy' (α.push Prod.snd) (β.push Prod.snd) (p (α.push Prod.fst) t) (p (β.push Prod.fst) s)]
end Split
