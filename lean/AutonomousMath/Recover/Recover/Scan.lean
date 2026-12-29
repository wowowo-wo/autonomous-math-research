import Recover.Budget

/-! # The tests at an interrupted pair -/
namespace Recover
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {U S T : Domain X} {P : Goal X} {D : ℕ}

variable {k : Account U P D} {A : Table X} {x y : X} {N : X → Finset X}

def scan (N : X → Finset X) (x y : X) : Finset (X × X) :=
  ((N y).image fun w => (x,w)) ∪ ((N x).image fun w => (y,w))

omit [Fintype X] in
theorem scan_size (b : ∀ z, (N z).card ≤ D) (x y : X) : (scan N x y).card ≤ 2*D := by
  unfold scan
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (b y)) (card_image_le.trans (b x))

omit [Fintype X] in
theorem hit_scan {d : Table X} (h : Hit N A d x y) :
    ∃ q ∈ scan N x y, A q.1 q.2 ≠ d q.1 q.2 := by
  rcases h with ⟨w,hw,m⟩|⟨w,hw,m⟩
  · exact ⟨(x,w), mem_union_left _ (mem_image_of_mem _ hw),m⟩
  · exact ⟨(y,w), mem_union_right _ (mem_image_of_mem _ hw),m⟩

structure Phase (k : Account U P D) (S : Domain X) (A : Table X) : Prop where
  go : Continue k S
  sub : S ⊆ U
  strong : Strong k.p S A
  ready : Ready S A
  raw : ∀ x y, ¬Known S x y → A x y = k.B x y

theorem Phase.save (s : Phase k S A) (t : T ⊆ S) {d : Table X} (hd : d ∈ T) :
    k.bill T d ≤ k.bill S d := by
  simpa using k.from_funds t (d := d) (a := 0) (by simpa using k.p.mono s.sub t d hd)

theorem Phase.miss (s : Phase k S A) (t : T ⊆ S) {d : Table X} (hd : d ∈ T)
    (h : Known T x y) (e : A x y ≠ d x y) : k.bill T d + 100*D ≤ k.bill S d :=
  k.from_funds t (s.strong.2 t d hd x y h e)

theorem Phase.error (s : Phase k S A) {d : Table X} (hd : d ∈ S)
    (e : A x y ≠ d x y) : k.B x y ≠ d x y := by
  rwa [← s.raw x y (fun h => e (s.strong.1 d hd x y h))]

theorem Phase.charge (s : Phase k S A) (h : Charge N A S x y) {d : Table X} (hd : d ∈ S)
    (nh : ¬ Hit N A d x y) : token k.B d (k.F d) x y := by
  obtain ⟨hs,hc⟩ := k.cert d (s.sub hd)
  rcases (h d hd (k.F d) hs hc).resolve_left nh with e|f|⟨z,f,g,_⟩
  · exact .inr (.inl (s.error hd e))
  · exact .inl f
  · exact .inr (.inr (.inr ⟨z,f,s.error hd (by
      rw [s.ready.symm z y,(k.met d (s.sub hd)).symm z y]; exact g)⟩))

end
end Recover
