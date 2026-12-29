import Recover.Scan

/-! # Reading a row and checking its prediction errors at adjacent rows -/

namespace Recover.Phase
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {U S T : Domain X} {P : Goal X} {D : ℕ}
  {k : Account U P D} {N : X → Finset X} {A d : Table X} {y w : X}

def manyScans (D : ℕ) (N : X → Finset X) (A d : Table X) (y : X) : Prop :=
  D ≤ 2 * ((N y).filter fun x => Hit N A d x y).card

def errors (A d : Table X) (y : X) : Finset X :=
  univ.filter fun z => A y z ≠ d y z

def affordable (D : ℕ) (A d : Table X) (y : X) : Prop :=
  (errors A d y).card * D ≤ Fintype.card X

/-- If the full row exposes few enough errors, read those columns at all
neighbors. Otherwise the first row is the entire test. -/
private def extra (D : ℕ) (N : X → Finset X) (A d : Table X) (y : X) :
    Finset (X × X) :=
  if affordable D A d y then N y ×ˢ errors A d y else ∅

private theorem extra_size (c : (N y).card = D) (A d : Table X) :
    (extra D N A d y).card ≤ Fintype.card X := by
  unfold extra
  split_ifs with small
  · rw [card_product, c, Nat.mul_comm]
    exact small
  · simp

/-- A non-hit either already lies in the certificate or has a previously
unknown certificate pair in one of the columns just checked. -/
private theorem discount (s : Phase k S A) (h : ¬ Full S y) (c : (N y).card = D)
    (z : ∀ x ∈ N y, Known S x y ∧ ¬ Full S x ∧ Charge N A S x y)
    (sub : T ⊆ S) (hd : d ∈ T) (full : Full T y)
    (check : ∀ x ∈ N y, ∀ v, A y v ≠ d y v → Known T x v)
    (few : ¬manyScans D N A d y) :
    k.bill T d + (Fintype.card X : ℝ) * 50 ≤ k.bill S d := by
  let G := (N y).filter fun x => ¬Hit N A d x y
  have charge (x) (hx : x ∈ G) :
      (¬Full S x ∧ (x,y) ∈ k.F d) ∨
        ∃ v, (x,v) ∈ k.F d ∧ ¬Known S x v ∧ Known T x v := by
    obtain ⟨mem,none⟩ := mem_filter.mp hx
    obtain ⟨known,incomplete,claim⟩ := z x mem
    obtain ⟨hs,hc⟩ := k.cert d (s.sub (sub hd))
    rcases (claim d (sub hd) (k.F d) hs hc).resolve_left none with e|f|⟨v,f,bad,new⟩
    · exact False.elim (e (s.strong.1 d (sub hd) x y known))
    · exact .inl ⟨incomplete,f⟩
    · exact .inr ⟨v,f,new,check x mem v bad⟩
  have half : D ≤ 2 * G.card := by
    unfold G
    unfold manyScans at few
    have count := card_filter_add_card_filter_not (s := N y) (fun x => Hit N A d x y)
    omega
  have hp : 0 < (D : ℝ) := Nat.cast_pos.mpr k.hd
  have scale := mul_le_mul_of_nonneg_left (show (D : ℝ) ≤ 2 * G.card by exact_mod_cast half)
    (show 0 ≤ (Fintype.card X : ℝ) / D by positivity)
  rw [div_mul_cancel₀ _ hp.ne'] at scale
  have gain := k.from_vertex s.sub sub hd (vertex_drop sub full h G charge)
  linarith only [scale, gain]

/-- The second batch is chosen from answers in the first one. The row agrees
on the entire branch, so the set of columns is the same for each input there. -/
theorem vertex_read (s : Phase k S A) (h : ¬ Full S y) (hw : ¬Known S y w)
    (c : (N y).card = D)
    (z : ∀ x ∈ N y, Known S x y ∧ ¬ Full S x ∧ Charge N A S x y) :
    Plan P S (fun d => k.bill S d + 3 -
      reward 50 (¬manyScans D N A d y ∧ affordable D A d y)) := by
  have pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨y⟩
  refine Plan.thin (Fintype.card X) pos _ ?_ (resume s.go s.sub hw)
  let R : Finset (X × X) := {y} ×ˢ univ
  have len : R.card = Fintype.card X := by simp [R]
  refine Plan.batch R fun d _ => ?_
  let T := readSet S R d
  have t : T ⊆ S := read_sub
  have full : Full T y :=
    fun v => known_read (y,v) (by simp [R])
  let Q := extra D N A d y
  refine Plan.batch Q fun e _ => ?_
  let V := readSet T Q e
  have vt : V ⊆ T := read_sub
  have sub := vt.trans t
  have fv := full.mono vt
  refine (s.go V sub (unknown_lt sub hw (fv w))).mono ?_
  intro a ha
  have size : (Q.card : ℝ) ≤ Fintype.card X :=
    Nat.cast_le.mpr (extra_size c A d)
  have save : k.bill V a + (Fintype.card X : ℝ) *
      reward 50 (¬manyScans D N A a y ∧ affordable D A a y) ≤ k.bill S a := by
    by_cases good : ¬manyScans D N A a y ∧ affordable D A a y
    · rw [reward, ite_eq_left good]
      apply discount s h c z sub ha fv _ good.1
      intro x hx v bad
      have eq : errors A d y = errors A a y := by
        ext j
        have hj : a y j = d y j := (vt ha).2 (y,j) (by simp [R])
        simp [errors, hj]
      have cheap : affordable D A d y := by
        unfold affordable
        rw [eq]
        exact good.2
      apply known_read (x,v)
      unfold Q extra
      rw [ite_eq_left cheap, eq]
      exact mem_product.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, bad⟩⟩
    · rw [reward, ite_eq_right good, mul_zero, add_zero]
      exact s.save sub ha
  rw [len]
  linarith only [size, save]

end
end Recover.Phase
