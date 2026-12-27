import R009Local
namespace Hex

/-- Accounting for width five. A group is a pair (number of cells, number of stacks).
    The second clause covers a large stack together with all the stacks in its pockets. -/
def Allowed (before : Nat) (g : Nat × Nat) : Prop :=
    g.1 ≤ 30*g.2 ∨ (g.1 ≤ 36 ∧ 2 ≤ g.2) ∨
    (g.2 = 1 ∧ (g.1=31 ∨ g.1=32) ∧
      ∃ l, 13 ≤ l ∧ l+g.1 ≤ 47 ∧ before%5=l%5)
def Order5 : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | x, a::l => Allowed x a ∧ Order5 (x+a.1) l

theorem credit {a b : Nat} (l : List (Nat × Nat)) (h : Order5 a l) (bound : a ≤ 30*b+2) :
    a + (l.map Prod.fst).sum ≤ 30*(b + (l.map Prod.snd).sum) + 2 := by
  induction l generalizing a b with
  | nil => simp;omega
  | cons g l ih =>
    have step : a+g.1 ≤ 30*(b+g.2)+2 := by
      rcases h.1 with e|e|⟨z,w,t,u,v,f⟩
      · omega
      · omega
      have : t=13 ∨ t=14 ∨ t=15 ∨ t=16 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> omega
    have := ih h.2 step
    simp only [List.map_cons,List.sum_cons]; omega

theorem bands5 {w k : Nat} (l : List (Nat × Nat)) (h : Order5 0 l)
    (a : (l.map Prod.fst).sum = w*5) (b : (l.map Prod.snd).sum = k) :
    (w+5)/6 ≤ k := by
  have := credit (a:=0) (b:=0) l h (by omega)
  omega

/-- Four strips in the upper two rows.
 Each strip owns an eight-slot window in the first row. Only the two endpoint
 slots are tracked. A missing endpoint can allow an extension in the second row.
 All contributions from other stacks are covered by [left,left+6] and 'extra'. -/
structure Strip where
  x : Int
  first : Prop
  last : Prop
def Strip.ok (s : Strip) := 0 ≤ s.x ∧ (s.last → s.x+7 < 32)
def Strip.covers (s : Strip) (y : Int) :=
   (s.x ≤ y ∧ y ≤ s.x+6) ∨ (¬s.first ∧ y=s.x-1) ∨ (¬s.last ∧ y=s.x+7)
def gap (s t : Strip) := s.x+7 ≤ t.x ∧ (s.last → t.first → s.x+7 < t.x)
def rest (l z y : Int) := (l ≤ y ∧ y ≤ l+6) ∨ y=z
def crowded (a b c d : Strip) (l z : Int) :=
  ∀ y : Int, 0 ≤ y → y < 32 →
    a.covers y ∨ b.covers y ∨ c.covers y ∨ d.covers y ∨ rest l z y

theorem three_marks {l z u v w : Int} (x : u+7 ≤ v) (y : v+7 ≤ w)
    (a : rest l z u) (b : rest l z v) (c : rest l z w) : False := by
  unfold rest at *;omega

theorem before_mark {s : Strip} {v : Int} (d : s.x+7 < v) : ¬ s.covers v := by
  unfold Strip.covers;omega
theorem after_mark {s : Strip} {v : Int} (d : v+1 < s.x) : ¬ s.covers v := by
  unfold Strip.covers;omega
theorem self_mark {s : Strip} (d : s.last) : ¬ s.covers (s.x+7) := by
  unfold Strip.covers
  rintro (e|⟨_,e⟩|⟨e,_⟩)
  · omega
  · omega
  · exact e d
theorem next_mark {s t : Strip} (g : gap s t) (d : s.last) (e : t.first) :
    ¬ t.covers (s.x+7) := by
  have := g.2 d e
  unfold Strip.covers
  rintro (x|⟨x,_⟩|⟨_,x⟩)
  · omega
  · exact x e
  · omega

/-- A failed right endpoint or failed next left endpoint charges exactly one mark.
    At most one such charge is available when 31 of 32 slots were used. -/
theorem marks9 {a b c d : Strip} {l z : Int} (ha : a.ok) (hb : b.ok) (hc : c.ok) (hd : d.ok)
    (g : gap a b) (h : gap b c) (i : gap c d)
    (paid : let A := a.last ∧ b.first
            let B := b.last ∧ c.first
            let C := c.last ∧ d.first
            let D := d.last
            (A ∧ B ∧ C) ∨ (A ∧ B ∧ D) ∨ (A ∧ C ∧ D) ∨ (B ∧ C ∧ D)) :
    ¬ crowded a b c d l z := by
  intro w
  have u := g.1
  have v := h.1
  have t := i.1
  have A (x : a.last ∧ b.first) : rest l z (a.x+7) := by
    clear paid
    have r := ha.1
    rcases w _ (by clear ha hb hc hd g h i; omega) (ha.2 x.1) with q|q|q|q|q
    · exact False.elim (self_mark x.1 q)
    · exact False.elim (next_mark g x.1 x.2 q)
    · exact False.elim (after_mark (by clear ha hb hc hd g h i; omega) q)
    · exact False.elim (after_mark (by clear ha hb hc hd g h i; omega) q)
    exact q
  have B (x : b.last ∧ c.first) : rest l z (b.x+7) := by
    clear paid
    have r := hb.1
    rcases w _ (by clear ha hb hc hd g h i; omega) (hb.2 x.1) with q|q|q|q|q
    · exact False.elim (before_mark (by clear ha hb hc hd g h i; omega) q)
    · exact False.elim (self_mark x.1 q)
    · exact False.elim (next_mark h x.1 x.2 q)
    · exact False.elim (after_mark (by clear ha hb hc hd g h i; omega) q)
    exact q
  have C (x : c.last ∧ d.first) : rest l z (c.x+7) := by
    clear paid
    have r := hc.1
    rcases w _ (by clear ha hb hc hd g h i; omega) (hc.2 x.1) with q|q|q|q|q
    · exact False.elim (before_mark (by clear ha hb hc hd g h i; omega) q)
    · exact False.elim (before_mark (by clear ha hb hc hd g h i; omega) q)
    · exact False.elim (self_mark x.1 q)
    · exact False.elim (next_mark i x.1 x.2 q)
    exact q
  have D (x : d.last) : rest l z (d.x+7) := by
    clear paid
    have r := hd.1
    rcases w _ (by clear ha hb hc hd g h i; omega) (hd.2 x) with q|q|q|q|q
    · exact False.elim (before_mark (by clear ha hb hc hd g h i; omega) q)
    · exact False.elim (before_mark (by clear ha hb hc hd g h i; omega) q)
    · exact False.elim (before_mark (by clear ha hb hc hd g h i; omega) q)
    · exact False.elim (self_mark x q)
    exact q
  rcases paid with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact three_marks (by clear ha hb hc hd g h i; omega) (by clear ha hb hc hd g h i; omega) (A p) (B q) (C r)
  · exact three_marks (by clear ha hb hc hd g h i; omega) (by clear ha hb hc hd g h i; omega) (A p) (B q) (D r)
  · exact three_marks (by clear ha hb hc hd g h i; omega) (by clear ha hb hc hd g h i; omega) (A p) (C q) (D r)
  · exact three_marks (by clear ha hb hc hd g h i; omega) (by clear ha hb hc hd g h i; omega) (B p) (C q) (D r)
#print axioms Hex.bands5
#print axioms Hex.marks9
end Hex
