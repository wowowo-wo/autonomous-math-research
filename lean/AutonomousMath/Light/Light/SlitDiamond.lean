import Light.SlitNorm
import Light.SlitLayer

namespace Light.Slit
noncomputable section
variable {ρ L : ℝ}

/-- Straight segments stay in the closed diamond. -/
theorem inside_segment {p q : Point} {t : ℝ} (hp : inside ρ L p) (hq : inside ρ L q)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    inside ρ L ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2) := by
  have h := sub_nonneg.mpr ht'
  have e : (1-t)*L+t*L = L := by ring
  refine ⟨add_nonneg (mul_nonneg h hp.1) (mul_nonneg ht hq.1),
    (add_le_add (mul_le_mul_of_nonneg_left hp.2.1 h)
      (mul_le_mul_of_nonneg_left hq.2.1 ht)).trans_eq e, ?_⟩
  simp only
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg h,abs_of_nonneg ht]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp.2.2 h)
    (mul_le_mul_of_nonneg_left hq.2.2 ht)).trans ?_
  rw [mul_left_comm (1-t), mul_left_comm t,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hρ
  apply le_min
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) h)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)).trans_eq (by ring)

namespace Diamond

theorem geodesic (hρ : 0 ≤ ρ) : Interpolates (Diamond ρ L) := by
  intro a b u hu hub
  by_cases e : dist a b = 0
  · have : u = 0 := by linarith
    exact ⟨a,by simp [this],by simp [this]⟩
  let t := u / dist a b
  have pos := dist_nonneg.lt_of_ne (Ne.symm e)
  have ht : 0 ≤ t := div_nonneg hu pos.le
  have ht' : t ≤ 1 := (div_le_one pos).mpr hub
  let z : Diamond ρ L :=
    ⟨_,inside_segment a.mem b.mem hρ ht ht'⟩
  have eq : t * dist a b = u := div_mul_cancel₀ _ e
  refine ⟨z,?_ ,?_⟩
  · apply Eq.trans _ eq
    change gauge ρ ((1-t)*a.p.1+t*b.p.1-a.p.1) ((1-t)*a.p.2+t*b.p.2-a.p.2) =
      t*gauge ρ (b.p.1-a.p.1) (b.p.2-a.p.2)
    rw [← gauge_scale _ _ _ _ ht]
    congr 1 <;> ring
  · apply Eq.trans _ (show (1-t)*dist a b = dist a b-u by linarith)
    change gauge ρ (b.p.1-((1-t)*a.p.1+t*b.p.1)) (b.p.2-((1-t)*a.p.2+t*b.p.2)) =
      (1-t)*gauge ρ (b.p.1-a.p.1) (b.p.2-a.p.2)
    rw [← gauge_scale _ _ _ _ (sub_nonneg.mpr ht')]
    congr 1 <;> ring

open Classical in
def pack (ρ : ℝ) (hl : 0 < L) (p : Point) : Diamond ρ L :=
  if h : inside ρ L p then ⟨p,h⟩ else ⟨_,tip_left hl⟩

theorem unpack (hl : 0 < L) {p : Point} (h : inside ρ L p) : pack ρ hl p = ⟨p,h⟩ := by
  simp [pack,h]

/-- The isolated diamond realizes the gluing data with no outside edges. -/
def model (ρ : ℝ) (hl : 0 < L) : Inserted ρ L (Diamond ρ L) where
  ι := pack ρ hl
  exterior := fun _ _ _ => False
  embed := by
    intro p q hp hq e
    rw [unpack hl ⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩, unpack hl hq] at e
    exact congrArg Diamond.p e
  chord := by
    intro p q hp hq
    rw [unpack hl hp, unpack hl hq]
    exact le_rfl
  approx := by
    rintro ⟨p,hp⟩ ⟨q,hq⟩ r hr
    refine ⟨_,hr,?_⟩
    have path : Broken ρ L (pack ρ hl) (fun _ _ _ => False)
        (pack ρ hl p) (pack ρ hl q) (0+gauge ρ (q.1-p.1) (q.2-p.2)) :=
      .chord .nil hp hq
    rw [unpack hl hp,unpack hl hq,zero_add] at path
    exact path

theorem realizes (hρ : 0 < ρ) (hr : ρ ≤ 1) (hl : 0 < L) {C : ℝ} (hc : 0 < C) :
    ∃ a b : Diamond ρ L, dist a b = L ∧ Rounds (1/10 * ρ) C 1 1 a b L := by
  obtain ⟨n,hn⟩ := exists_nat_ge (5*C)
  refine ⟨_,_,?_,(model ρ hl).one_round hρ hr hl hc hn le_rfl⟩
  change dist (pack ρ hl (0,0)) (pack ρ hl (L,0)) = L
  rw [unpack hl (tip_left hl), unpack hl (tip_right hl)]
  change gauge ρ (L-0) (0-0) = L
  rw [sub_zero,sub_zero,gauge_horiz hρ (by rw [abs_zero];positivity),abs_of_pos hl]

end Diamond
end
end Light.Slit
