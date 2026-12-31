import ProductBarycenters.Dual
namespace Split
variable {X Y : Type} {d : X → X → ℝ} {e : Y → Y → ℝ}
def Bar (d : X → X → ℝ) (b : Law X → X) := Short (W d) d b ∧ ∀ x, b (atom x) = x

def Tight (d : X → X → ℝ) :=
  ∀ (μ : Law X) (b : X) (r : ℝ), (∀ x, r + d b x ≤ μ.avg (fun z => d z x)) → r ≤ 0

def Splits (b : Law (X × Y) → X × Y) (d : X → X → ℝ) (e : Y → Y → ℝ) :=
  ∃ f g, Bar d f ∧ Bar e g ∧ ∀ μ, b μ = (f (μ.push Prod.fst),g (μ.push Prod.snd))

def Rigid (d : X → X → ℝ) (e : Y → Y → ℝ) :=
  ∀ b, Bar (addDist d e) b → Splits b d e

theorem W_pure (hd : Space d) (x y : X) : W d (atom x) (atom y) = d x y :=
  W_atom hd _ _

theorem W_map (hd : Space d) (he : Space e) {f : X → Y} (hf : Short d e f)
    (μ ν : Law X) : W e (μ.push f) (ν.push f) ≤ W d μ ν := by
  apply W_le he
  intro g hg
  exact le_W hd μ ν (f:=fun x => g (f x)) fun x y => (hg _ _).trans (hf x y)

theorem W_joint (hd : Space d) (he : Space e) (μ ν : Law (X × Y)) :
    W d (μ.push Prod.fst) (ν.push Prod.fst) + W e (μ.push Prod.snd) (ν.push Prod.snd) ≤
      W (addDist d e) μ ν := by
  apply le_sub_iff_add_le.mp
  refine W_le hd ?_
  intro f hf
  rw [le_sub_comm]
  refine W_le he ?_
  intro g hg
  have htest : Test (addDist d e) (fun z => f z.1 + g z.2) := by
    intro x y
    unfold addDist
    linarith [hf x.1 y.1,hg x.2 y.2]
  have h := le_W (hd.add he) μ ν htest
  rw [μ.add (fun x => f x.1) (fun x => g x.2),ν.add (fun x => f x.1) (fun x => g x.2)] at h
  simp only [Law.push]
  linarith

theorem W_pair (he : Space e) (μ : Law X) (f g : X → Y) :
    W e (μ.push f) (μ.push g) ≤ μ.avg (fun x => e (f x) (g x)) := by
  apply W_le he
  intro a ha
  have h := μ.mono (f:=fun x => a (f x)) (g:=fun x => e (f x) (g x) + a (g x))
    (fun x => sub_le_iff_le_add.mp (ha _ _))
  rw [μ.add (fun x => e (f x) (g x)) (fun x => a (g x))] at h
  exact sub_le_iff_le_add.mpr h

theorem W_replace (hd : Space d) (he : Space e) (μ : Law (X × Y)) (x : X) :
    W (addDist d e) μ ((μ.push Prod.snd).push (Prod.mk x)) ≤
    (μ.push Prod.fst).avg (fun z => d z x) := by
  have h := W_pair (hd.add he) μ (fun z => z) (fun z => (x,z.2))
  rw [Law.push_id] at h
  rw [Law.push_push]
  simpa only [addDist,he.self,add_zero,Law.push] using h

theorem W_rows (hd : Space d) (he : Space e) (μ : Law Y) (x y : X) :
    W (addDist d e) (μ.push (Prod.mk x)) (μ.push (Prod.mk y)) ≤ d x y := by
  have h := W_pair (hd.add he) μ (Prod.mk x) (Prod.mk y)
  simpa only [addDist,he.self,add_zero,Law.const] using h

theorem W_row (hd : Space d) (he : Space e) (μ ν : Law Y) (x : X) :
    W (addDist d e) (μ.push (Prod.mk x)) (ν.push (Prod.mk x)) ≤ W e μ ν := by
  apply W_map he (hd.add he)
  intro a b
  simp [addDist,hd.self]
end Split
