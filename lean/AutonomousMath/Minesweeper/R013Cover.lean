import R013Tiles
import Mathlib.Data.Int.Interval
namespace Sevens
open Finset
set_option maxHeartbeats 1500000
def blk (x y : ℤ) (w b : ℕ) :=
  (Ico x (x+↑w)) ×ˢ (Ico y (y+↑b))
lemma blk_size (x y : ℤ) (w b : ℕ) : (blk x y w b).card = w*b := by
  simp [blk, Int.card_Ico]
lemma covers {S : Finset Point} {w b l q e : ℕ}
    (hw : Fits S (region w b l q e)) (hl : l=2 ∨ l=3) (hb : q+2*e ≤ b) :
    (halo S).card ≤ (w+1)*(b+1)+2*(b-q+1)+(l-2)*(b-q-2*e+1) := by
  let A := blk (-1) (-1) (w+1) (b+1)
  let B := blk w (↑q-1) 2 (b-q+1)
  let C := blk (↑w+2) (↑q+↑(2*e)-1) (l-2) (b-q-2*e+1)
  have sub : halo S ⊆ A ∪ B ∪ C := by
    intro p hp
    have aux : ∃ a ∈ S, a.1 - 1 ≤ p.1 ∧ p.1 ≤ a.1 ∧ a.2 - 1 ≤ p.2 ∧ p.2 ≤ a.2 := by
      simp only [halo,grow,mem_union,mem_image] at hp
      rcases hp with ((h|⟨a,h,rfl⟩)|⟨z,h|⟨a,h,rfl⟩,rfl⟩)
      · exact ⟨p,h,by omega⟩
      · exact ⟨a,h,by dsimp [west]; omega⟩
      · exact ⟨z,h,by dsimp [north]; omega⟩
      · exact ⟨a,h,by dsimp [north,west]; omega⟩
    obtain ⟨a,ha,hpa⟩ := aux
    have hh := hw a ha
    unfold region box at hh
    simp only [A,B,C,blk,mem_union,mem_product,mem_Ico]
    omega
  have h := card_le_card sub
  have t := card_union_le (A ∪ B) C
  have s := card_union_le A B
  simp only [A,B,C,blk_size] at h t s
  omega
end Sevens
