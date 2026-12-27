import R009Window9
namespace Hex
open Tree
def ABC (p q : V) (s : Int) :=
  (p=(s+2,2) ∧ q=(s+3,2)) ∨
  (p=(s+2,2) ∧ (q=(s+2,3) ∨ q=(s+1,3))) ∨
  (p=(s+1,3) ∧ q=(s+2,3))

def Reach (p : V) (L : List V) : Prop :=
  (∀ x ∈ L, near p x 4) ∧ ∃ z : V, ∀ x ∈ L, x ≠ z → near p x 3

theorem reaches {t : Tree} (g : t.legal) (n : t.mass ≤ 16) : Reach t.root t.cells := by
  obtain ⟨z,_,h⟩ := one_tip g (d:=3) n
  exact ⟨bounded g (by omega), z,h⟩

theorem tip {p z x : V} {L : List V} (h : ∀ y ∈ L, y ≠ z → near p y 3)
    (e : x ∈ L) (f : ¬near p x 3) : x=z := by
  by_cases a : x=z
  · exact a
  exact False.elim (f (h _ e a))

theorem abcWindow {t : Tree} {L R : List V} {p q : V} {s : Int}
    (g : ABC p q s) (a : Reach p L) (b : Reach q R)
    (same : ∀ x, x ∈ t.cells ↔ x ∈ L ∨ x ∈ R)
    (nd : t.cells.Nodup) (fit : ∀ x ∈ t.cells, Fits 32 9 x) (lo : 0 ≤ s) :
    Window t s := by
  have n : (row0 t).Nodup := nd.filter _
  have in4 (x : V) (h : x ∈ t.cells) : near p x 4 ∨ near q x 4 :=
    ((same x).mp h).imp (a.1 x) (b.1 x)
  have outer (x : V) (h : x ∈ row0 t) :
      x.2=0 ∧ s ≤ x.1 ∧ x.1 ≤ s+7 ∧ x.1<32 := by
    obtain ⟨e,u⟩ := List.mem_filter.mp h
    have v : x.2 = 0 := beq_iff_eq.mp u
    have w := (fit x e).2.1
    have f := in4 _ e
    simp only [near] at f
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> omega
  refine ⟨lo,n,outer,?_⟩
  intro y hy count
  have h := in4 _ hy
  simp only [near] at h
  have range : s-1 ≤ y ∧ y ≤ s+7 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> omega
  by_cases mid : s ≤ y ∧ y ≤ s+6
  · exact .inl mid
  have ext : y=s-1 ∨ y=s+7 := by omega
  obtain ⟨ap,z,az⟩ := a
  obtain ⟨bp,w,bw⟩ := b
  have outside (x : V) (e : x ∈ t.cells) (f : ¬near p x 3) (k : ¬near q x 3) :
      x=z ∨ x=w :=
    ((same x).mp e).imp (fun m => tip az m f) (fun m => tip bw m k)
  have far : (y,1)=z ∨ (y,1)=w := by
    apply outside _ hy <;> unfold near <;>
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> omega
  rcases g with ⟨rfl,rfl⟩|other
  · rcases ext with rfl|rfl
    · refine .inr (.inl ⟨?_,rfl⟩)
      intro e
      have left (x : V) (hx : x ∈ t.cells) (u : x.1+x.2 = s) : x=z := by
        rcases (same x).mp hx with l|r
        · apply tip az l; unfold near; omega
        · have := bp _ r; unfold near at this; omega
      have eq := (left _ hy (by omega)).trans (left _ (List.mem_filter.mp e).1 (by omega)).symm
      exact absurd (Prod.mk.inj eq).2 (by decide)
    · refine .inr (.inr ⟨?_,rfl⟩)
      intro e
      have right (x : V) (hx : x ∈ t.cells) (u : x.1=s+7) : x=w := by
        rcases (same x).mp hx with l|r
        · have := ap _ l; unfold near at this; omega
        · apply tip bw r; unfold near; omega
      have eq := (right _ hy rfl).trans (right _ (List.mem_filter.mp e).1 rfl).symm
      exact absurd (Prod.mk.inj eq).2 (by decide)
  · have tight (x : V) (e : x ∈ row0 t) : x.1 ≤ s+6 := by
      have f := in4 _ (List.mem_filter.mp e).1
      simp only [near] at f
      rcases other with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> omega
    have ends (j : Int) (ej : j=s ∨ j=s+6) : (j,0)=z ∨ (j,0)=w := by
      have mem : (j,0) ∈ row0 t := by
        apply Classical.byContradiction
        intro bad
        have small : (row0 t).length ≤ 6 := by
          apply width (s:=if j=s then s+1 else s) n
          intro x hx
          have r := outer _ hx
          have k := tight _ hx
          have ne : x.1 ≠ j := by
            intro f
            have eq : x=(j,0) := Prod.ext f r.1
            exact bad (eq ▸ hx)
          split <;> omega
        omega
      apply outside _ (List.mem_filter.mp mem).1 <;> unfold near <;>
        rcases other with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> omega
    have e := ends s (.inl rfl)
    have f := ends (s+6) (.inr rfl)
    exfalso
    rcases e with rfl|rfl <;> rcases f with f|f <;> simp at f far <;> grind
#print axioms abcWindow

def Top (t : Tree) (s : Int) :=
  t.Built ∧ 31 ≤ t.mass ∧ (∀ x ∈ t.cells, Fits 32 9 x) ∧
  ∃ a b, t=merge a b ∧ (ABC a.root b.root s ∨ ABC b.root a.root s)

theorem Top.window {t : Tree} {s : Int} (g : Top t s) : Window t s := by
  obtain ⟨v,m,f,a,b,rfl,types⟩ := g
  obtain ⟨i,j,h,hi,hj,_,mi,_,mj,_,_,pi,pj⟩ := centers v m f
  cases h
  have ra := reaches hi.1 (by omega)
  have rb := reaches hj.1 mj
  unfold Interior at pi pj
  rcases types with ab|ba
  · refine abcWindow ab ra rb (fun x => by simp [cells,or_comm]) v.2 f ?_
    rcases ab with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [e] at pi <;> omega
  · refine abcWindow ba rb ra (fun x => by simp [cells]) v.2 f ?_
    rcases ba with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [e] at pj <;> omega

theorem obstruction {a b c d : Tree} {i j k m l z : Int}
    (A : Top a i) (B : Top b j) (C : Top c k) (D : Top d m)
    (ab : i ≤ j) (bc : j ≤ k) (cd : k ≤ m)
    (p : (row0 a ++ row0 b).Nodup) (q : (row0 b ++ row0 c).Nodup)
    (r : (row0 c ++ row0 d).Nodup)
    (big : 31 ≤ (row0 a).length+(row0 b).length+(row0 c).length+(row0 d).length)
    (cover : ∀ y : Int, 0 ≤ y → y < 32 →
      (y,1) ∈ a.cells ∨ (y,1) ∈ b.cells ∨ (y,1) ∈ c.cells ∨ (y,1) ∈ d.cells ∨ rest l z y) :
    False :=
  noWindows A.window B.window C.window D.window ab bc cd p q r big cover
#print axioms obstruction
end Hex
