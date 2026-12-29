import Recover.ModelCert
import Recover.Budget

/-! # The two input parameters -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {U S T : Domain X} {P : Goal X} {D : ℕ}

def edges (d : Table X) := sInf {k : ℕ | Realized d k}
def size (d : Table X) := sInf {k : ℕ | ∃ F : Finset (X × X), Cert d F ∧ F.card = k}

omit [Fintype X] in
theorem edges_le {d : Table X} {k : ℕ} (h : Realized d k) : edges d ≤ k :=
  Nat.sInf_le (s := {m | Realized d m}) h

omit [Fintype X] in
theorem size_le {d : Table X} {F : Finset (X × X)} (h : Cert d F) : size d ≤ F.card :=
  Nat.sInf_le (s := {k | ∃ G : Finset (X × X), Cert d G ∧ G.card = k}) ⟨F,h,rfl⟩

theorem realizes {d : Table X} (h : Metric d) : Realized d (edges d) :=
  Nat.sInf_mem (s := {m | Realized d m}) ⟨_,h.realized⟩

theorem optimal (d : Table X) : ∃ F : Finset (X × X), Cert d F ∧ F.card = size d := by
  have h : Cert d univ := by
    intro e _ a
    funext x y
    exact a (x,y) (mem_univ _)
  exact Nat.sInf_mem (s := {k | ∃ G : Finset (X × X), Cert d G ∧ G.card = k})
    ⟨_,univ,h,rfl⟩

theorem edges_size {d : Table X} (h : Metric d) : edges d ≤ size d := by
  obtain ⟨_,hf,e⟩ := optimal d
  exact (edges_le (hf.realized h)).trans e.le

theorem size_square (d : Table X) : size d ≤ Fintype.card X ^ 2 := by
  obtain ⟨F,_,e⟩ := optimal d
  rw [← e]
  exact (card_le_univ F).trans (by simp [pow_two])

theorem both_ways (d : Table X) :
    ∃ F : Finset (X × X), (Symmetric F ∧ Cert d F) ∧ F.card ≤ 2 * size d := by
  obtain ⟨F,c,h⟩ := optimal d
  refine ⟨F ∪ F.image Prod.swap,⟨?_,?_⟩,?_⟩
  · intro x y a
    rcases mem_union.mp a with t|t
    · exact mem_union_right _ (mem_image_of_mem Prod.swap t)
    obtain ⟨⟨w,z⟩,e,hz⟩ := mem_image.mp t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    exact mem_union_left _ e
  · exact fun e he ag => c e he fun q hq => ag q (mem_union_left _ hq)
  · rw [← h,two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

end
end Recover
