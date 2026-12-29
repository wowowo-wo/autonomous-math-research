import Multicoloring.Basic

/-! Exact sector extraction for the parity array of Ganz,
Hexagon 2612.09426v1, characteristic-two gadget. -/

namespace Multicoloring.Magic

variable {R : Type} [Ring R]

structure Line (X Y Z : R) : Prop where
  xx : X * X = 1
  yy : Y * Y = 1
  xy : X * Y = Z
  yx : Y * X = Z

structure Square (A B C D E F G H J : R) : Prop where
  r₁ : Line A B E
  r₂ : Line C D F
  r₃ : Line G H J
  c₁ : Line A C G
  c₂ : Line B D H
  c₃ : Line E F (-J)

variable {A B C D E F G H J : R}

private theorem strip {X Y U V : R} (hx : X * X = 1) (hy : Y * Y = 1)
    (h : X * U * Y = -(X * V * Y)) : U = -V := by
  have e := congrArg (fun z => X * z * Y) h
  simp only [mul_neg, neg_mul, ← mul_assoc, hx, one_mul] at e
  simpa only [mul_assoc, hy, mul_one] using e

theorem Square.antiAD (s : Square A B C D E F G H J) : A * D = -(D * A) := by
  apply strip (X := C) (Y := B) s.r₂.xx s.r₁.yy
  rw [← mul_assoc, s.c₁.yx, mul_assoc, s.c₂.yx, s.r₃.xy,
    ← mul_assoc, s.r₂.xy, mul_assoc, s.r₁.xy, s.c₃.yx, neg_neg]

theorem Square.antiBC (s : Square A B C D E F G H J) : B * C = -(C * B) := by
  apply strip (X := A) (Y := D) s.r₁.xx s.r₂.yy
  rw [← mul_assoc, s.r₁.xy, mul_assoc, s.r₂.xy, s.c₃.xy,
    ← mul_assoc, s.c₁.xy, mul_assoc, s.c₂.xy, s.r₃.xy]

section Sectors

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {a b c d e f g h j : Module.End K V}

def sector (X Y : Module.End K V) : Submodule K V :=
  LinearMap.ker (X - 1) ⊓ LinearMap.ker (Y - 1)

theorem mem_sector {x : V} : x ∈ sector a b ↔ a x = x ∧ b x = x := by
  simp [sector, sub_eq_zero]

theorem Square.swap (s : Square a b c d e f g h j) :
    ∀ x ∈ sector a b, d x ∈ sector (-a) b := by
  intro x hx
  obtain ⟨ha,hb⟩ := mem_sector.mp hx
  rw [mem_sector]
  change (-(a * d)) x = d x ∧ (b * d) x = d x
  rw [s.antiAD, neg_neg, s.c₂.xy, ← s.c₂.yx]
  simp [ha, hb]

theorem Square.swapBack (s : Square a b c d e f g h j) :
    ∀ x ∈ sector (-a) b, d x ∈ sector a b := by
  intro x hx
  obtain ⟨ha,hb⟩ := mem_sector.mp hx
  have hx' : a x = -x := by simpa using congrArg Neg.neg ha
  rw [mem_sector]
  change (a * d) x = d x ∧ (b * d) x = d x
  rw [s.antiAD, s.c₂.xy, ← s.c₂.yx]
  simp [hx', hb]

def Square.slope (s : Square a b c d e f g h j) : sector a b ≃ₗ[K] sector (-a) b where
  toFun x := ⟨d x, s.swap x x.property⟩
  invFun x := ⟨d x, s.swapBack x x.property⟩
  left_inv x := Subtype.ext (LinearMap.congr_fun s.r₂.yy x)
  right_inv x := Subtype.ext (LinearMap.congr_fun s.r₂.yy x)
  map_add' x y := Subtype.ext (map_add d x.val y.val)
  map_smul' r x := Subtype.ext (map_smul d r x.val)

private theorem sector_graph (two : (2 : K) ≠ 0) (aa : a * a = 1) (dd : d * d = 1)
    (ab : b * a = a * b) (bd : b * d = d * b) (da : d * a = -(a * d)) (z : V) :
    z ∈ sector d b ↔ ∃ x ∈ sector a b, z = x + d x := by
  rw [mem_sector]
  constructor
  · rintro ⟨hd,hb⟩
    have haa : a (a z) = z := LinearMap.congr_fun aa z
    have hba : b (a z) = a z := by
      change (b * a) z = _
      rw [ab, mul_apply_eq_comp, hb]
    have hda : d (a z) = -a z := by
      change (d * a) z = _
      rw [da, LinearMap.neg_apply, mul_apply_eq_comp, hd]
    refine ⟨(2 : K)⁻¹ • (z + a z), mem_sector.mpr ?_, ?_⟩
    · simp [haa, hba, hb, add_comm]
    · rw [map_smul, map_add, hd, hda, ← smul_add, add_add_add_comm, add_neg_cancel,
        add_zero, ← two_smul K, inv_smul_smul₀ two]
  · rintro ⟨x,hx,rfl⟩
    have hb := (mem_sector.mp hx).2
    have hdd : d (d x) = x := LinearMap.congr_fun dd x
    have hbd : b (d x) = d x := by
      change (b * d) x = _
      rw [bd, mul_apply_eq_comp, hb]
    simp [hb, hdd, hbd, add_comm]

theorem Square.graph (s : Square a b c d e f g h j) (two : (2 : K) ≠ 0) (z : V) :
    (z ∈ sector d b ↔ ∃ x : sector a b, z = x.val + (s.slope x).val) ∧
    (z ∈ sector (-d) b ↔ ∃ x : sector a b, z = x.val - (s.slope x).val) := by
  have ab := s.r₁.yx.trans s.r₁.xy.symm
  have bd := s.c₂.xy.trans s.c₂.yx.symm
  have da : d * a = -(a * d) := by rw [s.antiAD, neg_neg]
  rw [sector_graph two s.r₁.xx s.r₂.yy ab bd da,
    sector_graph two s.r₁.xx (show -d * -d = 1 by rw [neg_mul_neg, s.r₂.yy])
      ab (by rw [mul_neg, neg_mul, bd]) (by rw [neg_mul, mul_neg, da])]
  simp [Square.slope, Subtype.exists, sub_eq_add_neg]

end Sectors

end Multicoloring.Magic
