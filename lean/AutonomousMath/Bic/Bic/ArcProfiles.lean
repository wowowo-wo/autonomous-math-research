import Bic.ArcRegular
import Bic.Proper

/-! # Support data of a tight profile on a bounded truncation -/
noncomputable section
open Set
namespace Bic.Sector.Arc
variable {m k : ℕ} {R : ℝ} {X : Type*} [MetricSpace X] {i : Sector → X}

def value (i : Sector → X) (m : ℕ) (s : Family) (k : ℕ) (x : X) (v : Sector) :=
  -atPoint m s k v - dist x (i v)

def profile (i : Sector → X) (R : ℝ) (m : ℕ) (s : Family) (k : ℕ) (x : X) :=
  sSup (value i m s k x '' {v | v.r ≤ 8*R})

lemma profile_le (hR : 0 ≤ R) {s : Family} {x : X} {b : ℝ}
    (h : ∀ v : Sector, v.r ≤ 8*R → value i m s k x v ≤ b) :
    profile i R m s k x ≤ b := by
  have hn : ({v : Sector | v.r ≤ 8*R}).Nonempty := ⟨o,show 0 ≤ 8*R by positivity⟩
  exact csSup_le (hn.image _) (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)

lemma value_bound (hm : 0 < m) (hk : k ≤ m) (s : Family) (x : X)
    {v : Sector} (hv : v.r ≤ 8*R) : value i m s k x v ≤ 8*R := by
  unfold value
  linarith only [(abs_le.mp (atPoint_bound hm hk s v)).1,hv,dist_nonneg (x := x) (y := i v)]

lemma value_le (hm : 0 < m) (hk : k ≤ m) (s : Family) (x : X)
    {v : Sector} (hv : v.r ≤ 8*R) : value i m s k x v ≤ profile i R m s k x := by
  have hb : BddAbove (value i m s k x '' {u | u.r ≤ 8*R}) := by
    refine ⟨8*R,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact value_bound hm hk s x hu
  exact le_csSup hb (mem_image_of_mem _ hv)

lemma profile_bound (hm : 0 < m) (hk : k ≤ m) (s : Family) {x : X}
    (hx : dist x (i o) ≤ R) : |profile i R m s k x| ≤ 8*R := by
  have hR := dist_nonneg.trans hx
  refine abs_le.mpr ⟨?_,profile_le hR (fun _ hv => value_bound hm hk s x hv)⟩
  have ht := value_le (i := i) (v := o) hm hk s x (show (0:ℝ) ≤ 8*R by positivity)
  have ha : |atPoint m s k o| ≤ 0 := atPoint_bound hm hk s o
  unfold value at ht
  linarith only [ht,(abs_le.mp ha).2,hx,hR]

lemma profile_diff (hm : 0 < m) (hk : k+1 ≤ m) (hR : 0 ≤ R) (s : Family) (x : X) :
    |profile i R m s (k+1) x-profile i R m s k x| * m ≤ 16*R := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ha := show k ≤ m by omega
  rw [← le_div_iff₀ hp,abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    apply profile_le hR
    intro v hv
    have ht := value_le (i := i) hm ha s x hv
    have hb := (abs_le.mp ((le_div_iff₀ hp).mpr ((first_diff hm hk s v).trans
      (show 2*v.r ≤ 16*R by linarith)))).1
    unfold value at ht ⊢
    linarith only [hb,ht]
  · rw [sub_le_iff_le_add]
    apply profile_le hR
    intro v hv
    have ht := value_le (i := i) hm hk s x hv
    have hb := (abs_le.mp ((le_div_iff₀ hp).mpr ((first_diff hm hk s v).trans
      (show 2*v.r ≤ 16*R by linarith)))).2
    unfold value at ht ⊢
    linarith only [hb,ht]

lemma profile_second (hm : 0 < m) (hk : k+2 ≤ m) (hR : 0 ≤ R) (s : Family) (x : X) :
    2*profile i R m s (k+1) x ≤ profile i R m s k x+profile i R m s (k+2) x+32*R/(m:ℝ)^2 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply profile_le hR
  intro v hv
  have ht := value_le (i := i) hm (show k ≤ m by omega) s x hv
  have ht' := value_le (i := i) hm hk s x hv
  have hb := (abs_le.mp ((le_div_iff₀ (pow_pos hp 2)).mpr ((second_diff hm hk s v).trans
    (show 4*v.r ≤ 32*R by linarith)))).1
  unfold value at ht ht' ⊢
  linarith only [ht,ht',hb]

end Bic.Sector.Arc
