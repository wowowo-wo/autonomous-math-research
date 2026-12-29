import HellyGap.SubGap

/-! # Square grid drawings and uniform subdivision

Scale a unit square grid drawing by `l` and fill each segment with `l-1`
new vertices. Rounding both coordinates down and up recovers the unordered
endpoints of the original edge through any new vertex.
-/

namespace HellyGap.Planar

abbrev Cell := ℕ × ℕ

def UnitEdge (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ q.2+1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ q.1+1 = p.1))

theorem UnitEdge.symm {p q : Cell} (h : UnitEdge p q) : UnitEdge q p := by
  unfold UnitEdge at *
  omega

variable {V : Type} {G : SimpleGraph V} {n l : ℕ}

/-- A crossing-free drawing in a square with `n` lattice sites on each side. -/
def InGrid (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : V → Cell, Function.Injective f ∧ (∀ p, (f p).1 < n ∧ (f p).2 < n) ∧
    ∀ ⦃p q⦄, G.Adj p q → UnitEdge (f p) (f q)

theorem InGrid.mono (h : InGrid G n) {m : ℕ} (hm : n ≤ m) : InGrid G m := by
  obtain ⟨f,inj,b,e⟩ := h
  exact ⟨f,inj,fun p => ⟨(b p).1.trans_le hm,(b p).2.trans_le hm⟩,e⟩

theorem InGrid.order (h : InGrid G n) : Nat.card V ≤ n^2 := by
  obtain ⟨f,inj,b,_⟩ := h
  let g : V → Fin n × Fin n := fun p => (⟨_,(b p).1⟩,⟨_,(b p).2⟩)
  have i : Function.Injective g := fun _ _ he =>
    inj (Prod.ext (congrArg (fun x => x.1.val) he) (congrArg (fun x => x.2.val) he))
  have := Nat.card_le_card_of_injective g i
  rwa [Nat.card_prod,Nat.card_fin,← pow_two] at this

theorem InGrid.bipartite (h : InGrid G n) : G.IsBipartite := by
  obtain ⟨f,_,_,e⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun p => ⟨((f p).1+(f p).2)%2,by omega⟩) ?_⟩
  intro p q a eq
  have he : ((f p).1+(f p).2)%2 = ((f q).1+(f q).2)%2 := congrArg Fin.val eq
  have := e a
  unfold UnitEdge at this
  omega

theorem InGrid.degree (h : InGrid G n) (p : V) : Nat.card (G.neighborSet p) ≤ 4 := by
  obtain ⟨f,inj,_,e⟩ := h
  let d : G.neighborSet p → Bool × Bool := fun q =>
    (decide ((f p).1 = (f q).1),decide ((f p).1+(f p).2 < (f q).1+(f q).2))
  have i : Function.Injective d := by
    intro x y eq
    have hx := e x.property
    have hy := e y.property
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    simp only [d,decide_eq_decide] at h₁ h₂
    unfold UnitEdge at hx hy
    apply Subtype.ext
    apply inj
    apply Prod.ext <;> omega
  have := Nat.card_le_card_of_injective d i
  rw [Nat.card_eq_fintype_card (α := Bool × Bool)] at this
  exact this

/-- Interpolate one coordinate. -/
private def along (l t x y : ℕ) :=
  if x < y then l*x+t else if y < x then l*y+(l-t) else l*x

private def segment (l t : ℕ) (p q : Cell) : Cell :=
  (along l t p.1 q.1, along l t p.2 q.2)

private def scale (l : ℕ) (p : Cell) : Cell := (l*p.1,l*p.2)

private theorem along_same (l t x : ℕ) : along l t x x = l*x := by
  simp [along]

private theorem along_inc (l t x : ℕ) : along l t x (x+1) = l*x+t := by
  simp [along]

private theorem along_dec (l t x : ℕ) : along l t (x+1) x = l*x+(l-t) := by
  simp [along]

private theorem segment_rule {p q : Cell} (e : UnitEdge p q) (l : ℕ) :
    segment l 0 p q = scale l p ∧ segment l l p q = scale l q ∧
    (∀ i, i < l → UnitEdge (segment l i p q) (segment l (i+1) p q)) ∧
    ∀ i j, i < l → j < l → segment l i p q = segment l j p q → i = j := by
  unfold UnitEdge at e
  rcases e with ⟨e₁,e₂|e₂⟩ | ⟨e₁,e₂|e₂⟩ <;>
    simp only [UnitEdge,segment,scale,e₁,← e₂,along_same,along_inc,along_dec,Nat.mul_succ,
      Prod.mk.injEq] <;> (refine ⟨?_,?_,?_,?_⟩ <;> intros <;> (try simp only [true_and,and_true]) <;> first | trivial | omega)

private def lower (l : ℕ) (p : Cell) : Cell := (p.1/l,p.2/l)
private def upper (l : ℕ) (p : Cell) : Cell := ((p.1+(l-1))/l,(p.2+(l-1))/l)

private theorem round (hl : 0 < l) (x : ℕ) :
    (l*x+(l-1))/l = x := by
  rw [Nat.mul_add_div hl,Nat.div_eq_of_lt (by omega),Nat.add_zero]

private theorem floor {i : ℕ} (hi : i < l) (x : ℕ) : (l*x+i)/l = x := by
  rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,Nat.add_zero]

private theorem ceil {i : ℕ} (hp : 0 < i) (hi : i < l) (x : ℕ) :
    (l*x+i+(l-1))/l = x+1 := by
  apply Nat.div_eq_of_lt_le <;> rw [Nat.mul_comm _ l] <;> simp only [Nat.mul_succ] <;> omega

private theorem recover {p q : Cell} {i : ℕ} (e : UnitEdge p q) (hp : 0 < i) (hi : i < l) :
    (lower l (segment l i p q) = p ∧ upper l (segment l i p q) = q) ∨
    (lower l (segment l i p q) = q ∧ upper l (segment l i p q) = p) := by
  have hl : 0 < l := by omega
  have hp' : 0 < l-i := by omega
  have hi' : l-i < l := by omega
  unfold UnitEdge at e
  simp only [Prod.ext_iff]
  rcases e with ⟨e₁,e₂|e₂⟩ | ⟨e₁,e₂|e₂⟩ <;>
    simp only [lower,upper,segment,e₁,← e₂,along_same,along_inc,along_dec,
      floor hi,ceil hp hi,floor hi',ceil hp' hi',Nat.mul_div_cancel_left _ hl,round hl,true_and,true_or,or_true,and_true]


open Subdivision

variable [Finite V]

private def draw (f : V → Cell) (l : ℕ) : Space G l → Cell
  | .inl p => scale l (f p)
  | .inr (e,t) => segment l (t.val+1) (f e.val.1) (f e.val.2)

private def ends : Space G l → V × V
  | .inl p => (p,p)
  | .inr (e,_) => e.val

private theorem sorted (x : Space G l) : index (ends x).1 ≤ index (ends x).2 := by
  rcases x with p|⟨e,t⟩
  · exact le_rfl
  exact e.property.2

private theorem ends_draw {f : V → Cell}
    (edge : ∀ ⦃p q⦄, G.Adj p q → UnitEdge (f p) (f q)) (hl : 0 < l) (x : Space G l) :
    (lower l (draw f l x) = f (ends x).1 ∧ upper l (draw f l x) = f (ends x).2) ∨
    (lower l (draw f l x) = f (ends x).2 ∧ upper l (draw f l x) = f (ends x).1) := by
  rcases x with p|⟨e,t⟩
  · left
    simp only [lower,upper,draw,scale,ends,Nat.mul_div_cancel_left _ hl,round hl,
      Prod.mk.eta,and_self]
  exact recover (edge e.property.1) (Nat.succ_pos _) (show t.val+1 < l by omega)

private theorem ends_eq {f : V → Cell} (inj : Function.Injective f)
    (edge : ∀ ⦃p q⦄, G.Adj p q → UnitEdge (f p) (f q)) (hl : 0 < l)
    {x y : Space G l} (eq : draw f l x = draw f l y) : ends x = ends y := by
  have a := ends_draw edge hl x
  have b := ends_draw edge hl y
  rw [eq] at a
  have same : (ends x).1 = (ends y).1 ∧ (ends x).2 = (ends y).2 ∨
      (ends x).1 = (ends y).2 ∧ (ends x).2 = (ends y).1 := by
    rcases a with ⟨a₁,a₂⟩|⟨a₁,a₂⟩ <;> rcases b with ⟨b₁,b₂⟩|⟨b₁,b₂⟩
    · exact .inl ⟨inj (a₁.symm.trans b₁),inj (a₂.symm.trans b₂)⟩
    · exact .inr ⟨inj (a₁.symm.trans b₁),inj (a₂.symm.trans b₂)⟩
    · exact .inr ⟨inj (a₂.symm.trans b₂),inj (a₁.symm.trans b₁)⟩
    · exact .inl ⟨inj (a₂.symm.trans b₂),inj (a₁.symm.trans b₁)⟩
  rcases same with ⟨a,b⟩|⟨a,b⟩
  · exact Prod.ext a b
  have h := sorted x
  rw [a,b] at h
  have he : (ends y).1 = (ends y).2 :=
    (Finite.equivFin V).injective (Fin.ext (le_antisymm (sorted y) h))
  exact Prod.ext (a.trans he.symm) (b.trans he)

private theorem draw_inj {f : V → Cell} (inj : Function.Injective f)
    (edge : ∀ ⦃p q⦄, G.Adj p q → UnitEdge (f p) (f q)) (hl : 0 < l) :
    Function.Injective (draw (G := G) f l) := by
  intro x y eq
  have he := ends_eq inj edge hl eq
  rcases x with p|⟨e,i⟩ <;> rcases y with q|⟨d,j⟩
  · exact congrArg Sum.inl (congrArg Prod.fst he)
  · exact (d.property.1.ne ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))).elim
  · exact (e.property.1.ne ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)).elim
  have ed : e = d := Subtype.ext he
  subst d
  have ij := (segment_rule (edge e.property.1) l).2.2.2 (i.val+1) (j.val+1)
    (by omega) (by omega) eq
  have : i = j := Fin.ext (by omega)
  rw [this]

private theorem draw_node {f : V → Cell}
    (edge : ∀ ⦃p q⦄, G.Adj p q → UnitEdge (f p) (f q)) (e : Edge G) {i : ℕ} (hi : i ≤ l) :
    draw f l (node l e i) = segment l i (f e.val.1) (f e.val.2) := by
  have rule := segment_rule (edge e.property.1) l
  by_cases h : i = 0
  · subst i
    rw [first]
    exact rule.1.symm
  by_cases a : i < l
  · rw [node,dite_eq_right h,dite_eq_left a,draw]
    simp only [Nat.sub_add_cancel (show 1 ≤ i by omega)]
  have : i = l := by omega
  subst i
  rw [last (by omega)]
  exact rule.2.1.symm

/-- Subdividing every edge into `l` unit edges preserves the grid drawing. -/
theorem InGrid.subdivide (h : InGrid G n) (hl : 0 < l) :
    InGrid (Subdivision.graph G l) (l*n) := by
  obtain ⟨f,inj,b,e⟩ := h
  refine ⟨draw f l,draw_inj inj e hl,?_,?_⟩
  · intro p
    have a : ∃ v, lower l (draw f l p) = f v := by
      rcases ends_draw e hl p with h|h <;> exact ⟨_,h.1⟩
    obtain ⟨v,hv⟩ := a
    have hb : (lower l (draw f l p)).1 < n ∧ (lower l (draw f l p)).2 < n := hv ▸ b v
    rw [Nat.mul_comm]
    exact ⟨(Nat.div_lt_iff_lt_mul hl).mp hb.1,(Nat.div_lt_iff_lt_mul hl).mp hb.2⟩
  rintro _ _ ⟨_,d,i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    rw [draw_node e d hi.le,draw_node e d (Nat.succ_le_of_lt hi)]
  · exact (segment_rule (e d.property.1) l).2.2.1 i hi
  exact ((segment_rule (e d.property.1) l).2.2.1 i hi).symm

end HellyGap.Planar
