import R009Account
namespace Hex
open Tree
def row0 (t : Tree) := t.cells.filter (fun p => p.2 == 0)

theorem width {L : List V} {s : Int} {n : Nat} (nd : L.Nodup)
    (h : ∀ p ∈ L, p.2 = 0 ∧ s ≤ p.1 ∧ p.1 < s + n) : L.length ≤ n := by
  let w := (List.range n).map (fun (i : Nat) => (s+i,(0:Int)))
  have b : L ⊆ w := by
    intro p hp
    obtain ⟨r,u,v⟩ := h _ hp
    exact List.mem_map.mpr ⟨(p.1-s).toNat,List.mem_range.mpr (by omega),
      Prod.ext (by simp;omega) (by simp [r])⟩
  simpa [w] using nd.length_le_of_subset b

structure Window (t : Tree) (s : Int) : Prop where
  left : 0 ≤ s
  nd : (row0 t).Nodup
  span : ∀ p ∈ row0 t, p.2=0 ∧ s ≤ p.1 ∧ p.1 ≤ s+7 ∧ p.1<32
  extend : ∀ y, (y,1) ∈ t.cells → 7 ≤ (row0 t).length →
    (s ≤ y ∧ y ≤ s+6) ∨ ((s,0) ∉ row0 t ∧ y=s-1) ∨ ((s+7,0) ∉ row0 t ∧ y=s+7)

variable {t u : Tree} {s r : Int}
def frame (t : Tree) (s : Int) : Strip := ⟨s,(s,0) ∈ row0 t,(s+7,0) ∈ row0 t⟩

theorem Window.ok (h : Window t s) : (frame t s).ok :=
  ⟨h.left, fun e => (h.span _ e).2.2.2⟩

theorem Window.size (h : Window t s) : (row0 t).length ≤ 8 := by
  apply width (s:=s) h.nd
  intro p hp
  have hv := h.span p hp
  omega

theorem Window.full (h : Window t s) (e : 8 ≤ (row0 t).length) :
    (frame t s).first ∧ (frame t s).last := by
  constructor
  · apply Classical.byContradiction; intro a
    have b : (row0 t).length ≤ 7 := by
      apply width (s:=s+1) h.nd
      intro p hp
      have hv := h.span p hp
      have ne : p ≠ (s,0) := by rintro rfl; exact a hp
      have : p.1 ≠ s := fun f => ne (Prod.ext f (h.span _ hp).1)
      omega
    omega
  · apply Classical.byContradiction; intro a
    have b : (row0 t).length ≤ 7 := by
      apply width (s:=s) h.nd
      intro p hp
      have hv := h.span p hp
      have ne : p ≠ (s+7,0) := by rintro rfl; exact a hp
      have : p.1 ≠ s+7 := fun f => ne (Prod.ext f (h.span _ hp).1)
      omega
    omega

theorem separate (a : Window t s) (b : Window u r) (le : s ≤ r)
    (nd : (row0 t ++ row0 u).Nodup) (big : 15 ≤ (row0 t).length+(row0 u).length) :
    gap (frame t s) (frame u r) := by
  have low : s+7 ≤ r := by
    apply Classical.byContradiction; intro bad
    have k : (row0 t ++ row0 u).length ≤ 14 := by
      apply width (s:=s) nd
      intro p hp
      rcases List.mem_append.mp hp with h|h
      · have := a.span p h; omega
      · have := b.span p h; omega
    rw [List.length_append] at k
    omega
  refine ⟨low,?_⟩
  intro x y
  change s+7 < r
  apply Classical.byContradiction; intro bad
  have eq : r=s+7 := by omega
  subst r
  exact (List.nodup_append.mp nd).2.2 (s+7,0) x (s+7,0) y rfl

theorem Window.seven (h : Window t s) (e : 7 ≤ (row0 t).length) :
    (frame t s).first ∨ (frame t s).last := by
  apply Classical.byContradiction
  intro bad
  have b : (row0 t).length ≤ 6 := by
    apply width (s:=s+1) h.nd
    intro p hp
    have hv := h.span p hp
    have he : p.1 ≠ s := by
      intro f
      have eq : p = (s,0) := Prod.ext f hv.1
      subst p
      exact bad (.inl hp)
    have hf : p.1 ≠ s+7 := by
      intro f
      have eq : p = (s+7,0) := Prod.ext f hv.1
      subst p
      exact bad (.inr hp)
    omega
  omega

theorem noWindows {a b c d : Tree} {i j k m l z : Int}
    (A : Window a i) (B : Window b j) (C : Window c k) (D : Window d m)
    (ab : i ≤ j) (bc : j ≤ k) (cd : k ≤ m)
    (p : (row0 a ++ row0 b).Nodup) (q : (row0 b ++ row0 c).Nodup)
    (r : (row0 c ++ row0 d).Nodup)
    (big : 31 ≤ (row0 a).length+(row0 b).length+(row0 c).length+(row0 d).length)
    (cover : ∀ y : Int, 0 ≤ y → y < 32 →
      (y,1) ∈ a.cells ∨ (y,1) ∈ b.cells ∨ (y,1) ∈ c.cells ∨ (y,1) ∈ d.cells ∨ rest l z y) :
    False := by
  have sa := A.size
  have sb := B.size
  have sc := C.size
  have sd := D.size
  apply marks9 (l:=l) (z:=z) A.ok B.ok C.ok D.ok
    (separate A B ab p (by omega)) (separate B C bc q (by omega))
    (separate C D cd r (by omega))
  · have h1 := A.full
    have h2 := B.full
    have h3 := C.full
    have h4 := D.full
    have k1 := A.seven (by omega)
    have k2 := B.seven (by omega)
    have k3 := C.seven (by omega)
    have k4 := D.seven (by omega)
    clear A B C D ab bc cd p q r cover
    by_cases a8 : 8 ≤ (row0 a).length
    · obtain ⟨_,al⟩ := h1 a8
      by_cases b8 : 8 ≤ (row0 b).length
      · obtain ⟨bf,bl⟩ := h2 b8
        by_cases c8 : 8 ≤ (row0 c).length
        · obtain ⟨cf,cl⟩ := h3 c8
          exact k4.elim (fun df => .inl ⟨⟨al,bf⟩,⟨bl,cf⟩,cl,df⟩)
            (fun dl => .inr (.inl ⟨⟨al,bf⟩,⟨bl,cf⟩,dl⟩))
        obtain ⟨df,dl⟩ := h4 (by omega)
        exact k3.elim (fun cf => .inr (.inl ⟨⟨al,bf⟩,⟨bl,cf⟩,dl⟩))
          (fun cl => .inr (.inr (.inl ⟨⟨al,bf⟩,⟨cl,df⟩,dl⟩)))
      obtain ⟨cf,cl⟩ := h3 (by omega)
      obtain ⟨df,dl⟩ := h4 (by omega)
      exact k2.elim (fun bf => .inr (.inr (.inl ⟨⟨al,bf⟩,⟨cl,df⟩,dl⟩)))
        (fun bl => .inr (.inr (.inr ⟨⟨bl,cf⟩,⟨cl,df⟩,dl⟩)))
    obtain ⟨_,bl⟩ := h2 (by omega)
    obtain ⟨cf,cl⟩ := h3 (by omega)
    obtain ⟨df,dl⟩ := h4 (by omega)
    exact .inr (.inr (.inr ⟨⟨bl,cf⟩,⟨cl,df⟩,dl⟩))
  intro y hy ht
  rcases cover y hy ht with h|h|h|h|h
  · exact .inl (A.extend y h (by omega))
  · exact .inr (.inl (B.extend y h (by omega)))
  · exact .inr (.inr (.inl (C.extend y h (by omega))))
  · exact .inr (.inr (.inr (.inl (D.extend y h (by omega)))))
  exact .inr (.inr (.inr (.inr h)))
#print axioms noWindows
end Hex
