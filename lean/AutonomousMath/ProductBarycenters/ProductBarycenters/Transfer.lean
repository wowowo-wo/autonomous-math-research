import ProductBarycenters.Projection
import ProductBarycenters.Collapse
namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}

def Doss (d : X → X → ℝ) (μ : Law X) (b : X) :=
  ∀ x, d b x ≤ μ.avg (fun z => d z x)

theorem Bar.doss (hd : Space d) {b : Law X → X} (hb : Bar d b) (μ : Law X) :
    Doss d μ (b μ) := by
  intro x
  have h := hb.1 μ (atom x)
  rwa [hb.2,W_atom hd] at h

theorem receive (hd : Space d) (hi : Injective d) (μ : Law X) (u : X)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, d u x ≤ μ.avg (fun z => d z x) + r) :
    ∃ f : Law X → ℝ → X, (∀ x, f (atom x) 0 = x) ∧ f μ r = u ∧
      ∀ α β t s, d (f α t) (f β s) ≤ W d α β + |t-s| := by
  let q := addDist (W d) (fun t s : ℝ => |t-s|)
  have hq : Space q := (W_space hd).add ⟨fun t => by simp,abs_sub_comm,abs_sub_le⟩
  let R := fun p x => p = (atom x,(0:ℝ)) ∨ (p = (μ,r) ∧ x = u)
  have hx (x : X) : d u x ≤ q (μ,r) (atom x,0) := by
    simpa [q,addDist,W_atom hd,abs_of_nonneg hr] using h x
  have hs : ∀ i x j y, R i x → R j y → d x y ≤ q i j := by
    rintro i x j y (rfl|⟨rfl,rfl⟩) (rfl|⟨rfl,rfl⟩)
    · simp [q,addDist,W_pure hd]
    · rw [hd.symm,hq.symm]
      exact hx x
    · exact hx y
    rw [hd.self,hq.self]
  obtain ⟨f,hf,he⟩ := hi q hq R hs
  exact ⟨fun α t => f (α,t),fun x => he _ x (.inl rfl),he _ _ (.inr ⟨rfl,rfl⟩),
    fun α β t s => hf (α,t) (β,s)⟩

theorem transfer (hd : Space d) (he : Space e) (id' : Injective d) (ie : Injective e)
    (μ : Law (X × Y)) (u : X) (v : Y) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ x, d u x ≤ (μ.push Prod.fst).avg (fun z => d z x) + r)
    (hy : ∀ y, r + e v y ≤ (μ.push Prod.snd).avg (fun z => e z y)) :
    ∃ b, Bar (addDist d e) b ∧ b μ = (u,v) := by
  let p := μ.push Prod.snd
  have hs (y) : r + e v y ≤ W e p (atom y) := by rw [W_atom he]; exact hy y
  obtain ⟨f,hf,fu,fl⟩ := receive hd id' _ u hr hx
  obtain ⟨g,gv,hg,gl⟩ := collapse (W_space he) he ie atom (W_pure he) p v hr hs
  let a := fun ν => max 0 (r-W e p ν)
  have ha (y : Y) : a (atom y) = 0 :=
    max_eq_left (by linarith [hs y,he.nn v y])
  have hap : a p = r := by simp [a,(W_space he).self,hr]
  refine ⟨fun ν => (f (ν.push Prod.fst) (a (ν.push Prod.snd)),g (ν.push Prod.snd)),
    ⟨?_,?_⟩,?_⟩
  · intro α β
    have h := gl (α.push Prod.snd) (β.push Prod.snd)
    change _ + |a _ - a _| ≤ _ at h
    change d _ _ + e _ _ ≤ W (addDist d e) α β
    linarith [fl (α.push Prod.fst) (β.push Prod.fst) (a (α.push Prod.snd)) (a (β.push Prod.snd)),
      W_joint hd he α β]
  · intro z
    simp [ha,hf,hg]
  change (f _ (a p),g p) = _
  rw [hap,fu,gv]
end Split
