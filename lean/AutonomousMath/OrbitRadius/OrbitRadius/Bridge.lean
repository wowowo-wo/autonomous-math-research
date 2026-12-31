import OrbitRadius.Data

namespace OrbitRadius
variable {Q : Type}

structure Bridge (d : Mat Q) where
  w : Q → Q → ℝ
  pos : ∀ x y, 0 < w x y
  first : ∀ x y z, w x z ≤ d.d x y + w y z
  second : ∀ x y z, w x z ≤ w x y + d.d y z
  left : ∀ x y z, d.d x z ≤ w x y + w z y
  right : ∀ x y z, d.d x z ≤ w y x + w y z

namespace Bridge
variable {d : Mat Q}

noncomputable def cost (b : Bridge d) : Bool × Q → Bool × Q → ℝ
  | (false,x), (true,y) => b.w x y
  | (true,x), (false,y) => b.w y x
  | (_,x), (_,y) => d.d x y

noncomputable def metric (b : Bridge d) : Mat (Bool × Q) where
  d := b.cost
  refl := by rintro ⟨_|_,x⟩ <;> exact d.refl x
  symm := by
    rintro ⟨_|_,x⟩ ⟨_|_,y⟩ <;> first | rfl | exact d.symm _ _
  pos := by
    rintro ⟨_|_,x⟩ ⟨_|_,y⟩ h
    · exact d.pos (fun e => h (by rw [e]))
    · exact b.pos _ _
    · exact b.pos _ _
    exact d.pos (fun e => h (by rw [e]))
  tri := by
    rintro ⟨_|_,x⟩ ⟨_|_,y⟩ ⟨_|_,z⟩
    · exact d.tri x y z
    · exact b.first x y z
    · exact b.left x y z
    · exact b.second x y z
    · simpa only [cost,d.symm z y,add_comm (d.d y z)] using b.first z y x
    · exact b.right x y z
    · simpa only [cost,d.symm y x,add_comm (d.d x y)] using b.second z y x
    exact d.tri x y z

theorem internal (b : Bridge d) : Internal d b.metric := by
  rintro (_|_) x y <;> rfl

end Bridge
end OrbitRadius
