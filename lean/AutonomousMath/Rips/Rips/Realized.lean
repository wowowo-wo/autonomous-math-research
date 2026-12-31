import Rips.Inclusion
import Rips.Homotopy
import Mathlib.Topology.Homotopy.Equiv

namespace Rips
open Finset Classical
noncomputable section
variable {X : Type} [Fintype X] {K H : Finset (Finset X)} {p : X → X}

def embed (h : K ⊆ H) : C(↥(Space K),↥(Space H)) where
  toFun w := ⟨w.val, w.property.1,w.property.2.1,by
    obtain ⟨s,hs,hw⟩ := w.property.2.2
    exact ⟨s,h hs,hw⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def backwards (h : Retracts K H p) : C(↥(Space H),↥(Space K)) where
  toFun w := ⟨push p w.val,push_nonneg p w.property.1,(push_sum p w.val).trans w.property.2.1,by
    obtain ⟨s,hs,hw⟩ := w.property.2.2
    exact ⟨s.image p,h.back s hs,fun _ hy => push_zero p hw hy⟩⟩
  continuous_toFun := ((continuous_push p).comp continuous_subtype_val).subtype_mk _

def realize (h : Retracts K H p) : ContinuousMap.HomotopyEquiv (↥(Space K)) (↥(Space H)) where
  toFun := embed h.sub
  invFun := backwards h
  left_inv := (chain_homotopic h.chain (ContinuousMap.id _) ((backwards h).comp (embed h.sub))
    (fun _ => rfl) (fun _ => rfl)).symm
  right_inv := (touch_homotopic h.step (ContinuousMap.id _) ((embed h.sub).comp (backwards h))
    (fun w => (push_id w.val).symm) (fun _ => rfl)).symm

theorem embed_natural {A B C D : Finset (Finset X)}
    (ab : A ⊆ B) (cd : C ⊆ D) (ac : A ⊆ C) (bd : B ⊆ D) :
    (embed bd).comp (embed ab) = (embed cd).comp (embed ac) := by
  exact ContinuousMap.ext fun _ => Subtype.ext rfl

end
end Rips
