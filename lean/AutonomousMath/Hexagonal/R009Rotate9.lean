import R009Charges9
namespace Hex.Bands
open Tree
def rot (p : V) : V := (31-p.1,8-p.2)
def rev (L : List V) := L.map rot
def spin : Tree → Tree
  | seed p => seed (rot p)
  | merge a b => merge (spin a) (spin b)

@[simp] theorem twice (x : V) : rot (rot x) = x := by
  apply Prod.ext <;> simp [rot] <;> omega
@[simp] theorem twiceL (L : List V) : rev (rev L) = L := by
  induction L <;> simp_all [rev]
@[simp] theorem app (L R : List V) : rev (L++R) = rev L ++ rev R := List.map_append
@[simp] theorem orient (t : Tree) : (spin t).cells = rev t.cells := by
  induction t <;> simp_all [spin,cells,rev]
@[simp] theorem pivot (t : Tree) : (spin t).root = rot t.root := by
  induction t <;> simp_all [spin,root]
@[simp] theorem wtSpin (t : Tree) : (spin t).mass = t.mass := by simp [mass,rev]
theorem legalSpin {t : Tree} (h : t.legal) : (spin t).legal := by
  induction t with
  | seed => trivial
  | merge a b ia ib =>
    refine ⟨ia h.1,ib h.2.1,?_,by simpa using h.2.2.2⟩
    have e := h.2.2.1
    simp [pivot,Adj,dirs,sub,rot] at e ⊢
    omega

theorem nodupSpin {L : List V} (nd : L.Nodup) : (rev L).Nodup := by
  induction L with
  | nil => simp [rev]
  | cons a l ih =>
    obtain ⟨h,k⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih k⟩
    intro e
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp e
    have : x=a := by simpa using congrArg rot eq
    exact h (this ▸ hx)

theorem rotfit {p : V} (h : Fits 32 9 p) : Fits 32 9 (rot p) := by
  simp [Fits,rot] at h ⊢;omega

def Valid (t : Tree) := t.Built ∧ t.mass=32 ∧ ∀ x ∈ t.cells, Fits 32 9 x
theorem rotate {t : Tree} (h : Valid t) : Valid (spin t) := by
  refine ⟨⟨legalSpin h.1.1,by rw [orient];exact nodupSpin h.1.2⟩,by simpa using h.2.1,?_⟩
  intro x hx
  rw [orient] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact rotfit (h.2.2 _ hy)

def Span (L : List V) (r : Int) := ∃ s : Int, ∀ x ∈ L, x.2=r → s ≤ x.1 ∧ x.1 ≤ s+6

theorem spanRev {L : List V} {r : Int} (h : Span L r) : Span (rev L) (8-r) := by
  obtain ⟨s,f⟩ := h
  refine ⟨25-s,?_⟩
  intro x hx e
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simp [rot] at e ⊢
  have := f y hy (by omega)
  omega

theorem bandSpan {a b : Tree} (v : Valid (merge a b)) (p : a.root.2 ≤ 4)
    (q : b.root.2 ≤ 4) : Span (merge a b).cells 7 := by
  obtain ⟨i,j,e,pa,pb,ad,ma,_,mb,_,_⟩ := splitLarge v.1 (by have := v.2.1;omega)
  cases e
  have step := (beside ad (show near b.root b.root 0 by simp [near])).1
  refine ⟨min a.root.1 b.root.1 - 4,?_⟩
  intro x hx h
  rcases List.mem_append.mp hx with l|l
  · have := (reaches pb.1 mb).1 x l
    unfold near at this;omega
  · have := (reaches pa.1 (by omega)).1 x l
    unfold near at this;omega

theorem towardsTop {a b : Tree} (v : Valid (merge a b)) (ra : a.root.2 ≤ 3)
    (rb : b.root.2 ≤ 3) : ∃ s, Top (merge a b) s := by
  obtain ⟨i,j,e,_,_,ad,_,_,_,_,_,p,q⟩ := centers v.1 (by have := v.2.1;omega) v.2.2
  cases e
  suffices z : ∃ s, ABC a.root b.root s ∨ ABC b.root a.root s by
    obtain ⟨s,w⟩ := z
    exact ⟨s,v.1,by have := v.2.1;omega,v.2.2,a,b,rfl,w⟩
  have xx := p.2.2.1
  have yy := q.2.2.1
  have facts : (a.root.2=b.root.2 → a.root.1=b.root.1+1 ∨ b.root.1=a.root.1+1) ∧
      (a.root.2<b.root.2 → b.root.1=a.root.1 ∨ b.root.1=a.root.1-1) ∧
      (b.root.2<a.root.2 → a.root.1=b.root.1 ∨ a.root.1=b.root.1-1) := by
    simp [Adj,dirs,sub] at ad;omega
  clear ad
  by_cases r : a.root.2=b.root.2
  · rcases facts.1 r with c|c
    · by_cases d : a.root.2=2
      · refine ⟨b.root.1-2,.inr (.inl ⟨?_,?_⟩)⟩ <;> apply Prod.ext <;> simp <;> omega
      · refine ⟨b.root.1-1,.inr (.inr (.inr ⟨?_,?_⟩))⟩ <;> apply Prod.ext <;> simp <;> omega
    · by_cases d : a.root.2=2
      · refine ⟨a.root.1-2,.inl (.inl ⟨?_,?_⟩)⟩ <;> apply Prod.ext <;> simp <;> omega
      · refine ⟨a.root.1-1,.inl (.inr (.inr ⟨?_,?_⟩))⟩ <;> apply Prod.ext <;> simp <;> omega
  by_cases lt : a.root.2<b.root.2
  · refine ⟨a.root.1-2,.inl (.inr (.inl ⟨?_,?_⟩))⟩
    · apply Prod.ext <;> simp <;> omega
    rcases facts.2.1 lt with h|h
    · left;apply Prod.ext <;> simp <;> omega
    right;apply Prod.ext <;> simp <;> omega
  refine ⟨b.root.1-2,.inr (.inr (.inl ⟨?_,?_⟩))⟩
  · apply Prod.ext <;> simp <;> omega
  rcases facts.2.2 (by omega) with h|h
  · left;apply Prod.ext <;> simp <;> omega
  right;apply Prod.ext <;> simp <;> omega
#print axioms towardsTop
end Hex.Bands
