import RankFour.Basic

/-! A finite family of four-cycle tests. The first factor acts first. -/

namespace RankFour.CycleGraph

abbrev Slot := Fin 4

structure Data (I T : Type) where
  slot : I → Slot
  wire : T → Slot → I
  neg : T → Slot → Bool
  correct : ∀ t i, slot (wire t i) = i

namespace Data

variable {I T : Type} (g : Data I T)
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

def factor (v : I → (Module.End K E)ˣ) (t : T) (i : Slot) : (Module.End K E)ˣ :=
  if g.neg t i then -v (g.wire t i) else v (g.wire t i)

def product (v : I → (Module.End K E)ˣ) (t : T) : (Module.End K E)ˣ :=
  g.factor v t 3 * g.factor v t 2 * g.factor v t 1 * g.factor v t 0

end Data
end RankFour.CycleGraph
