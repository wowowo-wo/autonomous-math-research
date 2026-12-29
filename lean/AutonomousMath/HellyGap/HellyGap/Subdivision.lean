import HellyGap.Size

/-! # Uniform subdivision of a finite graph

Orient each edge by an arbitrary enumeration. An edge receives precisely
one path of length l. We bound lengths from below by the distance to a
fixed old vertex, extended along the path. -/
namespace HellyGap.Subdivision

variable {V : Type} [Finite V] {G : SimpleGraph V} {l : ℕ}

noncomputable def index (v : V) : ℕ := (Finite.equivFin V v).val

abbrev Edge (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2 ∧ index p.1 ≤ index p.2}

abbrev Space (G : SimpleGraph V) (l : ℕ) := V ⊕ (Edge G × Fin (l-1))

def old (G : SimpleGraph V) (l : ℕ) (p : V) : Space G l := .inl p

def node (l : ℕ) (e : Edge G) (t : ℕ) : Space G l :=
  if h₀ : t = 0 then old G l e.val.1 else
    if h : t < l then .inr (e,⟨t-1,by omega⟩) else old G l e.val.2

def graph (G : SimpleGraph V) (l : ℕ) : SimpleGraph (Space G l) where
  Adj p q := p ≠ q ∧ ∃ (e : Edge G) (i : ℕ), i < l ∧
    ((p = node l e i ∧ q = node l e (i+1)) ∨ (p = node l e (i+1) ∧ q = node l e i))
  symm := ⟨by
    rintro _ _ ⟨ne,e,i,h,(⟨a,b⟩|⟨a,b⟩)⟩
    · exact ⟨ne.symm,e,i,h,.inr ⟨b,a⟩⟩
    · exact ⟨ne.symm,e,i,h,.inl ⟨b,a⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem order (G : SimpleGraph V) (l : ℕ) :
    Nat.card (Space G l) ≤ Nat.card V + Nat.card V * Nat.card V * (l-1) := by
  have h := Nat.card_le_card_of_injective (Subtype.val : Edge G → V × V) Subtype.val_injective
  rw [Nat.card_prod] at h
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem segment (e : Edge G) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l) :
    ∃ w : (graph G l).Walk (node l e a) (node l e b), w.length ≤ b-a := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨.nil,by simp⟩
  | succ b h ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    by_cases eq : node l e b = node l e (b+1)
    · rw [← eq]
      exact ⟨w,by omega⟩
    have step : (graph G l).Adj (node l e b) (node l e (b+1)) :=
      ⟨eq,e,b,hb,.inl ⟨rfl,rfl⟩⟩
    refine ⟨w.append (.cons step .nil),?_⟩
    simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil]
    omega

theorem first (l : ℕ) (e : Edge G) : node l e 0 = old G l e.val.1 := by
  rw [node,dite_eq_left rfl]

theorem last (hl : 0 < l) (e : Edge G) : node l e l = old G l e.val.2 := by
  rw [node,dite_eq_right hl.ne',dite_eq_right (lt_irrefl l)]

private theorem ends (hl : 0 < l) (e : Edge G) :
    ∃ w : (graph G l).Walk (old G l e.val.1) (old G l e.val.2), w.length ≤ l := by
  rw [← first l e,← last hl e]
  exact (by simpa only [Nat.sub_zero] using segment (l := l) e (Nat.zero_le l) le_rfl)

theorem arc (hl : 0 < l) {p q : V} (edge : G.Adj p q) :
    ∃ w : (graph G l).Walk (old G l p) (old G l q), w.length ≤ l := by
  rcases le_total (index p) (index q) with h|h
  · exact ends hl ⟨(p,q),edge,h⟩
  obtain ⟨w,hw⟩ := ends hl (G := G) ⟨(q,p),edge.symm,h⟩
  exact ⟨w.reverse,by rw [SimpleGraph.Walk.length_reverse]; exact hw⟩

theorem stretch_walk (hl : 0 < l) {p q : V} (w : G.Walk p q) :
    ∃ u : (graph G l).Walk (old G l p) (old G l q), u.length ≤ l*w.length := by
  induction w with
  | nil => exact ⟨.nil,by simp⟩
  | cons e w ih =>
    obtain ⟨u,h⟩ := arc hl e
    obtain ⟨v,g⟩ := ih
    refine ⟨u.append v,?_⟩
    rw [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,Nat.mul_succ]
    omega


theorem near_old (hl : 0 < l) (x : Space G l) :
    ∃ (p : V) (w : (graph G l).Walk x (old G l p)), w.length ≤ l/2 := by
  rcases x with p|⟨e,t⟩
  · exact ⟨p,.nil,Nat.zero_le _⟩
  have ht : t.val+1 < l := by omega
  have at_t : node l e (t.val+1) = Sum.inr (e,t) := by
    rw [node,dite_eq_right (Nat.succ_ne_zero _),dite_eq_left ht]
    rfl
  rw [← at_t]
  by_cases h : t.val+1 ≤ l/2
  · have left := segment (l := l) e (Nat.zero_le (t.val+1)) ht.le
    rw [first] at left
    obtain ⟨w,hw⟩ := left
    exact ⟨e.val.1,w.reverse,by rw [SimpleGraph.Walk.length_reverse]; omega⟩
  · have right := segment e ht.le le_rfl
    rw [last hl] at right
    obtain ⟨w,hw⟩ := right
    exact ⟨e.val.2,w,by omega⟩

theorem connected (hg : G.Connected) (hl : 0 < l) : (graph G l).Connected := by
  have : Nonempty V := hg.nonempty
  constructor
  intro x y
  obtain ⟨p,w,_⟩ := near_old hl x
  obtain ⟨q,v,_⟩ := near_old hl y
  obtain ⟨u,_⟩ := hg.exists_walk_length_eq_dist p q
  obtain ⟨a,_⟩ := stretch_walk hl u
  exact ⟨w.append (a.append v.reverse)⟩

end HellyGap.Subdivision
