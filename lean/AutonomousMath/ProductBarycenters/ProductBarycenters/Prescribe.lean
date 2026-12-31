import ProductBarycenters.Transfer
namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

def flipBar (b : Law (X × Y) → X × Y) (μ : Law (Y × X)) :=
  (b (μ.push Prod.swap)).swap

theorem Bar.flip (hd : Space d) (he : Space e) {b : Law (X × Y) → X × Y}
    (hb : Bar (addDist d e) b) : Bar (addDist e d) (flipBar b) := by
  constructor
  · intro μ ν
    have k : Short (addDist e d) (addDist d e) Prod.swap := by
      intro x y
      simp [addDist,add_comm]
    have h := (hb.1 _ _).trans (W_map (he.add hd) (hd.add he) k μ ν)
    simpa only [flipBar,addDist,Prod.fst_swap,Prod.snd_swap,add_comm] using h
  intro x
  simp [flipBar,hb.2]

theorem prescribe (hd : Space d) (he : Space e) (ix : Injective d) (iy : Injective e)
    (μ : Law (X × Y)) (z : X × Y) :
    Doss (addDist d e) μ z ↔ ∃ b, Bar (addDist d e) b ∧ b μ = z := by
  constructor
  swap
  · rintro ⟨b,hb,rfl⟩
    exact hb.doss (hd.add he) μ
  intro hz
  obtain ⟨u,v⟩ := z
  let f := fun x => d u x - (μ.push Prod.fst).avg (fun z => d z x)
  let g := fun y => (μ.push Prod.snd).avg (fun z => e z y) - e v y
  have sep (x : X) (y : Y) : f x ≤ g y := by
    have h := hz (x,y)
    unfold addDist at h
    rw [μ.add (fun z => d z.1 x) (fun z => e z.2 y)] at h
    simp only [f,g,Law.push]
    linarith
  let r := sSup (Set.range f)
  have hlo (x) : f x ≤ r :=
    le_csSup (show BddAbove (Set.range f) from ⟨g v,by rintro _ ⟨x,rfl⟩; exact sep x v⟩)
      (Set.mem_range_self _)
  have hhi (y) : r ≤ g y :=
    csSup_le ⟨f u,Set.mem_range_self _⟩ (by rintro _ ⟨x,rfl⟩; exact sep x y)
  rcases le_total 0 r with hr|hr
  · exact transfer hd he ix iy μ u v hr
      (fun x => by have h := hlo x; unfold f at h; linarith)
      (fun y => by have h := hhi y; unfold g at h; linarith)
  obtain ⟨b,hb,hz'⟩ := transfer he hd iy ix (μ.push Prod.swap) v u (neg_nonneg.mpr hr)
    (fun y => by
      have h := hhi y
      simp only [g,Law.push,Prod.fst_swap] at h ⊢
      linarith)
    (fun x => by
      have h := hlo x
      simp only [f,Law.push,Prod.snd_swap] at h ⊢
      linarith)
  exact ⟨flipBar b,hb.flip he hd,by simp [flipBar,hz']⟩
end Split
