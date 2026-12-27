import R006Grid
namespace Rect
abbrev Board (k : Nat) := inside (2*k) (2*k)
abbrev Group := V → Prop
def Live (k : Nat) (p : V) (s : Group) :=
  (∃ x, s x) ∧ ∀ x, s x → Board k x ∧ k ≤ dist p x
def Reach (k : Nat) (q : V) (s t : Group) :=
  ∀ y, t y → ∃ x, s x ∧ dist y x ≤ 1 ∧ k ≤ dist q x

structure Invariant (k : Nat) (f : V → Group → Prop) : Prop where
  origin : ∃ s, f (0,0) s
  live : ∀ p s, f p s → Live k p s
  next : ∀ p s, f p s → ∀ q, Board k q → dist p q ≤ 1 →
    ∃ t, f q t ∧ Reach k q s t

theorem allSites {k : Nat} {f : V → Group → Prop} (h : Invariant k f)
    (p : V) (hp : Board k p) : ∃ s, f p s := by
  suffices ∀ n : Nat, ∀ p : V, Board k p → p.1 + p.2 ≤ n → ∃ s, f p s by
    apply this (p.1+p.2).toNat p hp; omega
  intro n
  induction n with
  | zero =>
    intro p b e
    unfold Board inside at b
    rw [show p = (0,0) from Prod.ext (by dsimp; omega) (by dsimp; omega)]
    exact h.origin
  | succ n ih =>
    intro p b e
    have b' := b
    unfold Board inside at b'
    let q : V := if 0 < p.1 then (p.1-1,p.2) else (p.1,max 0 (p.2-1))
    obtain ⟨s,hs⟩ := ih q (by unfold Board inside q; split <;> dsimp <;> omega)
      (by unfold q; split <;> dsimp <;> omega)
    obtain ⟨t,ht,_⟩ := h.next q s hs p b (by unfold dist q; split <;> dsimp <;> omega)
    exact ⟨t,ht⟩

theorem invariantSquare {k : Nat} {f : V → Group → Prop} (h : Invariant k f) :
    Square k := by
  intro c hc
  apply infinite
  let Ready := fun t x n => ∃ y, dist x y ≤ 1 ∧ Safe k c t y n
  have finite : ∀ n t, ∃ s, f (c t) s ∧ ∀ x, s x → Ready t x n := by
    intro n
    induction n with
    | zero =>
      intro t
      obtain ⟨s,hs⟩ := allSites h _ (hc t).1
      refine ⟨s,hs,fun x hx => ⟨x,by simp [dist],?_⟩⟩
      exact (h.live _ _ hs).2 x hx
    | succ n ih =>
      intro t
      obtain ⟨s,hs,ih'⟩ := ih (t+1)
      have step := (hc t).2
      obtain ⟨u,hu,r⟩ := h.next _ _ hs (c t) (hc t).1 (by unfold dist at *; omega)
      refine ⟨u,hu,?_⟩
      intro x hx
      obtain ⟨y,hy,d,safe⟩ := r _ hx
      obtain ⟨b,s'⟩ := (h.live _ _ hs).2 _ hy
      exact ⟨y,d,b,safe,s',ih' _ hy⟩
  intro n
  obtain ⟨s,hs,v⟩ := finite n 0
  obtain ⟨x,hx⟩ := (h.live _ _ hs).1
  obtain ⟨y,_,hy⟩ := v _ hx
  exact ⟨y,hy⟩

structure Iso (k : Nat) where
  toV : V → V
  onto : ∀ y, ∃ x, toV x = y
  legal : ∀ p, Board k (toV p) ↔ Board k p
  metric : ∀ p q, dist (toV p) (toV q) = dist p q
def Iso.id (k : Nat) : Iso k where
  toV := fun p => p
  onto := fun y => ⟨y,rfl⟩
  legal := fun _ => Iff.rfl
  metric := fun _ _ => rfl
def Iso.comp {k : Nat} (a b : Iso k) : Iso k where
  toV := fun p => a.toV (b.toV p)
  onto := by
    intro y
    obtain ⟨x,rfl⟩ := a.onto y
    obtain ⟨z,rfl⟩ := b.onto x
    exact ⟨z,rfl⟩
  legal := fun p => (a.legal _).trans (b.legal _)
  metric := fun p q => (a.metric _ _).trans (b.metric _ _)
def image (i : V → V) (s : Group) : Group := fun x => ∃ y, s y ∧ i y = x

structure Local (k : Nat) (f : V → Group → Prop) : Prop where
  origin : ∃ s, f (0,0) s
  live : ∀ p s, f p s → Live k p s
  next : ∀ p s, f p s → ∀ q, Board k q → dist p q = 1 →
    ∃ i : Iso k, ∃ p' t, f p' t ∧ i.toV p' = q ∧ Reach k q s (image i.toV t)

def Close {k : Nat} (f : V → Group → Prop) (p : V) (s : Group) : Prop :=
  ∃ i : Iso k, ∃ x t, f x t ∧ i.toV x = p ∧ image i.toV t = s

theorem localSquare {k : Nat} {f : V → Group → Prop} (h : Local k f) : Square k := by
  apply invariantSquare (f:=Close (k:=k) f)
  constructor
  · obtain ⟨s,hs⟩ := h.origin
    exact ⟨_,Iso.id k,_,_,hs,rfl,rfl⟩
  · rintro _ _ ⟨i,p,s,g,rfl,rfl⟩
    obtain ⟨⟨x,hx⟩,a⟩ := h.live _ _ g
    refine ⟨⟨_,x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [i.metric,i.legal]
    exact a y hy
  · rintro _ _ ⟨i,p,s,g,rfl,rfl⟩ q b d
    obtain ⟨y,rfl⟩ := i.onto q
    rw [i.metric] at d
    by_cases eq : dist p y = 0
    · have : p = y := by unfold dist at eq; apply Prod.ext <;> omega
      subst y
      refine ⟨_,⟨_,_,_,g,rfl,rfl⟩,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,⟨_,hx,rfl⟩,by simp [dist],by rw [i.metric];exact ((h.live _ _ g).2 _ hx).2⟩
    obtain ⟨j,q,t,z,hq,r⟩ := h.next _ _ g y ((i.legal _).mp b) (by omega)
    refine ⟨_,⟨i.comp j,_,_,z,congrArg i.toV hq,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,dw,sw⟩ := r _ ⟨v,hv,rfl⟩
    exact ⟨_,⟨w,hw,rfl⟩,by change dist (i.toV _) (i.toV w) ≤ 1; rw [i.metric];exact dw, by rw [i.metric]; exact sw⟩
end Rect
