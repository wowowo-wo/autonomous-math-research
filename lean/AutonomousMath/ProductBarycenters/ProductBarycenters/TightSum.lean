import ProductBarycenters.Projection

namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

theorem tight_add [Nonempty X] [Nonempty Y] (hd : Space d) (he : Space e) :
    Tight (addDist d e) ↔ Tight d ∧ Tight e := by
  constructor
  · intro ht
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y⟩ := ‹Nonempty Y›
    constructor
    · intro μ b r h
      apply ht (μ.push fun z => (z,y)) (b,y) r
      rintro ⟨u,v⟩
      change r + (d b u + e y v) ≤ μ.avg (fun z => d z u + e y v)
      rw [μ.add (fun z => d z u) (fun _ => e y v),μ.const]
      rw [he.symm y v, ← add_assoc]
      exact add_le_add_left (h u) _
    · intro μ b r h
      apply ht (μ.push fun z => (x,z)) (x,b) r
      rintro ⟨u,v⟩
      change r + (d x u + e b v) ≤ μ.avg (fun z => d x u + e z v)
      rw [μ.add (fun _ => d x u) (fun z => e z v),μ.const]
      rw [hd.symm x u, add_left_comm]
      exact add_le_add_right (h v) _
  · rintro ⟨tx,ty⟩ μ ⟨a,b⟩ r h
    apply tx (μ.push Prod.fst) a r
    intro x
    have k := ty (μ.push Prod.snd) b (r + d a x - μ.avg (fun z => d z.1 x))
    apply sub_nonpos.mp
    apply k
    intro y
    have hh := h (x,y)
    change r + (d a x + e b y) ≤ μ.avg (fun z => d z.1 x + e z.2 y) at hh
    rw [μ.add (fun z => d z.1 x) (fun z => e z.2 y)] at hh
    change r + d a x - μ.avg (fun z => d z.1 x) + e b y ≤ μ.avg (fun z => e z.2 y)
    linarith

theorem separated_add (hd : Space d) (he : Space e) (sd : Separated d) (se : Separated e) :
    Separated (addDist d e) := by
  intro p q h
  unfold addDist at h
  exact Prod.ext (sd _ _ (by linarith [hd.nn p.1 q.1,he.nn p.2 q.2]))
    (se _ _ (by linarith [hd.nn p.1 q.1,he.nn p.2 q.2]))

def SmallStep (d : X → X → ℝ) := ∀ r : ℝ, 0 < r → ∃ x y, x ≠ y ∧ d x y ≤ r

theorem small_add [Nonempty Y] (he : Space e) (h : SmallStep d) : SmallStep (addDist d e) := by
  intro r hr
  obtain ⟨x,y,hxy,hc⟩ := h r hr
  obtain ⟨z⟩ := ‹Nonempty Y›
  exact ⟨(x,z),(y,z),fun a => hxy (congrArg Prod.fst a),by simpa [addDist,he.self] using hc⟩

end Split
