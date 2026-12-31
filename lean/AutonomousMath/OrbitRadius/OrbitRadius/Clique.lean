import OrbitRadius.TwoCopies

namespace OrbitRadius

variable {Q I : Type} {d : Mat Q} {r : Mat Bool} {k : I → (Q ≃ Q)}

theorem Clique.bridge [Nonempty I] [Finite I] (hk : ∀ i, Iso d (k i))
    (h : Clique d (2*r.d false true) k) :
    ∃ b : Bridge d, Carries r k b.metric := by
  let t := r.d false true
  have ht : 0 < t := r.pos (by decide)
  let l (x y : Q) := Finite.exists_min (fun i : I => d.d (k i x) y)
  let a (x y : Q) := (l x y).choose
  let w (x y : Q) := t + d.d (k (a x y) x) y
  have le (x y : Q) (i : I) : w x y ≤ t + d.d (k i x) y :=
    add_le_add_right ((l x y).choose_spec i) _
  have pos (x y : Q) : 0 < w x y := add_pos_of_pos_of_nonneg ht (d.nn _ _)
  have first (x y z : Q) : w x z ≤ d.d x y + w y z := by
    apply (le x z (a y z)).trans
    unfold w
    linarith [d.tri (k (a y z) x) (k (a y z) y) z, hk (a y z) x y]
  have second (x y z : Q) : w x z ≤ w x y + d.d y z := by
    apply (le x z (a x y)).trans
    unfold w
    linarith [d.tri (k (a x y) x) y z]
  have left (x y z : Q) : d.d x z ≤ w x y + w z y := by
    let i := a x y
    let j := a z y
    have e : d.d (k i z) (k j z) ≤ 2*t := h i j z
    change _ ≤ (t + d.d (k i x) y) + (t + d.d (k j z) y)
    linarith [hk i x z, d.tri (k i x) y (k i z),d.tri (k i z) (k j z) y,d.symm y (k i z)]
  have right (x y z : Q) : d.d x z ≤ w y x + w y z := by
    let i := a y x
    let j := a y z
    have e : d.d (k i y) (k j y) ≤ 2*t := h i j y
    change _ ≤ (t + d.d (k i y) x) + (t + d.d (k j y) z)
    linarith [d.tri x (k i y) z, d.tri (k i y) (k j y) z,d.symm x (k i y)]
  refine ⟨⟨w,pos,first,second,left,right⟩,?_⟩
  intro i x
  exact (le x (k i x) i).trans (by rw [d.refl,add_zero])

end OrbitRadius
