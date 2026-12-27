import Plans
namespace Cooling65.Packing

def turn (u : Job) : Job := ⟨u.r,u.l⟩
theorem rot (z : Job) : turn (turn z) = z := rfl
theorem rotScore (z : Job) : score (turn z) = score z := by
  by_cases l : z.l.w=0 <;> by_cases r : z.r.w=0 <;> simp [score,turn,l,r,Nat.add_comm]
theorem rotCost (e : Nat) (z : Job) : price e (turn z) = price e z := by
  by_cases l : z.l.w=0 <;> by_cases r : z.r.w=0 <;> simp [price,turn,l,r,Nat.add_comm,Nat.min_comm]
theorem rotThreshold (e : Nat) (z : Job) : threshold e (turn z) = threshold e z := by
  simp [threshold,turn,Nat.min_comm]

variable {A B P Q : Job} {f g : Seg → Seg}
theorem Exchange.turnBoth (h : Exchange A B P Q f g) :
    Exchange (turn A) (turn B) (turn P) (turn Q) g f where
  left := h.right
  right := h.left
  gain := by simp only [rotScore]; exact h.gain
theorem Exchange.reverse (h : Exchange A B P Q f g) : Exchange B A Q P f g where
  left := h.left.rev
  right := h.right.rev
  gain := by have := h.gain; omega

theorem crossAll (e : Nat) (sa : Split A) (sb : Split B)
    (left : B.l.stop≤A.l.x) (right : A.r.stop≤B.r.x) :
    ∃ P Q f g, Exchange A B P Q f g ∧ price e P ≤ price e A ∧ price e Q ≤ price e B := by
  by_cases c : B.l.w ≤ A.r.w
  · exact crossed e A B sa sb left right c
  obtain ⟨P,Q,f,g,ex,u,v⟩ := crossed e (turn B) (turn A) sb.symm sa.symm right left
    (show A.r.w ≤ B.l.w by omega)
  rw [rotCost] at u v
  exact ⟨turn Q,turn P,g,f,ex.turnBoth.reverse,by rw [rotCost];exact v,by rw [rotCost];exact u⟩

def Before (A B : Job) :=
  (A.l.w=0 ∨ A.l.stop ≤ B.l.x) ∧ (A.r.w=0 ∨ A.r.stop ≤ B.r.x)

theorem separateAll (e : Nat) (sb : Split B) (h : Before A B) :
    ∃ P Q f g, Exchange A B P Q f g ∧ price e P ≤ max (price e A) (threshold e B) ∧
      price e Q ≤ price e B := by
  by_cases ord : B.l.stop≤B.r.stop
  · exact separate e A B sb h.1 h.2 ord
  obtain ⟨P,Q,f,g,ex,u,v⟩ := separate e (turn A) (turn B) sb.symm h.2 h.1
    (show B.r.stop ≤ B.l.stop by omega)
  rw [rotCost,rotThreshold] at u
  rw [rotCost] at v
  exact ⟨turn P,turn Q,g,f,ex.turnBoth,by rw [rotCost];exact u,by rw [rotCost];exact v⟩

variable {s : Instance} {J : Plan} {a b : Nat}

theorem ordered (best : Best s J) (ha : a∈s.ids) (hb : b∈s.ids) (ne : a≠b)
    (ra : Regular s a) (rb : Regular s b) (sa : Split (J a)) (sb : Split (J b)) :
    Before (J a) (J b) ∨ Before (J b) (J a) := by
  have ca := best.1.fit a ha
  have cb := best.1.fit b hb
  rw [ra] at ca
  rw [rb] at cb
  have cross (l : (J b).l.stop≤(J a).l.x) (r : (J a).r.stop≤(J b).r.x) : False := by
    obtain ⟨P,Q,f,g,ex,u,v⟩ := crossAll s.e sa sb l r
    exact noExchange best ha hb ne ex (by rw [ra]; omega) (by rw [rb]; omega)
  have rev (l : (J a).l.stop≤(J b).l.x) (r : (J b).r.stop≤(J a).r.x) : False := by
    obtain ⟨P,Q,f,g,ex,u,v⟩ := crossAll s.e sb sa l r
    exact noExchange best hb ha (Ne.symm ne) ex (by rw [rb]; omega) (by rw [ra]; omega)
  have := best.1.apart a ha b hb ne
  unfold Independent Apart at this
  unfold Split at sa sb
  unfold Before
  by_cases l : (J a).l.stop≤(J b).l.x
  · by_cases r : (J b).r.stop≤(J a).r.x
    · exact False.elim (rev l r)
    left; omega
  by_cases r : (J a).r.stop≤(J b).r.x
  · exact False.elim (cross (by omega) r)
  right; omega

theorem lengthGap (best : Best s J) (ha : a∈s.ids) (hb : b∈s.ids) (ne : a≠b)
    (ra : Regular s a) (rb : Regular s b) (sb : Split (J b))
    (h : Before (J a) (J b)) : s.len a < threshold s.e (J b) := by
  have ca := best.1.fit a ha
  have cb := best.1.fit b hb
  rw [ra] at ca
  rw [rb] at cb
  obtain ⟨P,Q,f,g,ex,u,v⟩ := separateAll s.e sb h
  by_cases lt : s.len a < threshold s.e (J b)
  · exact lt
  exact False.elim (noExchange best ha hb ne ex (by rw [ra];omega) (by rw [rb];omega))

def pivot (A : Job) := min A.l.stop A.r.stop

theorem splitPrice (e : Nat) (h : Split A) : 3*pivot A+2*e ≤ price e A := by
  unfold Split at h
  unfold price pivot Seg.stop
  rw [ite_eq_right (show A.l.w≠0 by omega),ite_eq_right (show A.r.w≠0 by omega)]
  omega

theorem growth (best : Best s J) (ha : a∈s.ids) (hb : b∈s.ids) (ne : a≠b)
    (ra : Regular s a) (rb : Regular s b) (sa : Split (J a)) (sb : Split (J b))
    (h : Before (J a) (J b)) : 3*pivot (J a) ≤ 2*pivot (J b) := by
  have lop := splitPrice s.e sa
  have fit := best.1.fit a ha
  rw [ra] at fit
  have gap := lengthGap best ha hb ne ra rb sb h
  unfold threshold at gap
  unfold pivot at *; omega

-- Three consecutive boundaries between two jobs suffice to separate lengths.
def After (Z B : Job) :=
  (B.l.w=0 ∨ Z.l.stop ≤ B.l.x) ∧ (B.r.w=0 ∨ Z.r.stop ≤ B.r.x)

theorem fourGroups {x y z : Nat} (best : Best s J) (ha : a∈s.ids) (hb : b∈s.ids)
    (hx : x∈s.ids) (hy : y∈s.ids) (hz : z∈s.ids)
    (ax : a≠x) (xy : x≠y) (yz : y≠z)
    (ra : Regular s a) (rb : Regular s b)
    (rx : Regular s x) (ry : Regular s y) (rz : Regular s z)
    (sx : Split (J x)) (sy : Split (J y)) (sz : Split (J z))
    (ax' : Before (J a) (J x)) (xy' : Before (J x) (J y)) (yz' : Before (J y) (J z))
    (zb : After (J z) (J b)) (used : (J b).l.w + (J b).r.w > 0) :
    s.len a < s.len b := by
  have gap := lengthGap best ha hx ax ra rx sx ax'
  have u := growth best hx hy xy rx ry sx sy xy'
  have v := growth best hy hz yz ry rz sy sz yz'
  have fit := best.1.fit b hb
  rw [rb] at fit
  have lo : pivot (J z)+1+s.e ≤ price s.e (J b) := by
    unfold Split at sz
    unfold After at zb
    unfold pivot price
    split <;> split <;> unfold Seg.stop at * <;> omega
  unfold threshold at gap
  unfold pivot at *; omega

theorem normalForm (ok : Legal s J) :
    ∃ K, Legal s K ∧
      (∀ a∈s.ids, ∀ b∈s.ids, a≠b → Regular s a → Regular s b →
        Split (K a) → Split (K b) → Before (K a) (K b) ∨ Before (K b) (K a)) ∧
      (∀ a∈s.ids, ∀ b∈s.ids, a≠b → Regular s a → Regular s b →
        Split (K b) → Before (K a) (K b) → s.len a < threshold s.e (K b)) := by
  obtain ⟨K,best⟩ := optimal ok
  exact ⟨K,best.1,fun _ ha _ hb => ordered best ha hb,
    fun _ ha _ hb => lengthGap best ha hb⟩

#print axioms normalForm
#print axioms fourGroups
end Cooling65.Packing

