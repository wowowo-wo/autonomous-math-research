import R009Lock9
import R009Budget9
namespace Hex.Bands
open Tree

def regular (L : List V) (x : Nat) : Totals :=
  ⟨1,x,0,L.countP high,L.countP low,L.countP (onRow 0),L.countP (onRow 8),L.countP low⟩

def slant (L : List V) : Totals :=
  ⟨1,0,1,L.countP high,L.countP low,L.countP (onRow 0),L.countP (onRow 8),0⟩

theorem chargeA {L : List V} (c : Cap L 8 0) : Budget (regular L 0) := by
  rcases c with ⟨e,b,f,l⟩
  constructor <;> simp only [regular] <;> omega

theorem chargeBC {L : List V} {k : Nat} (c : Cap L 7 k) (n : k ≤ 2)
    (loss : 2 ≤ L.countP low → L.countP high ≤ 8) : Budget (regular L 1) := by
  rcases c with ⟨e,b,f,l⟩
  constructor <;> simp only [regular] <;> omega

theorem chargeD {a b : Tree} (g : (merge a b).Built) (m : (merge a b).mass=32)
    (ra : a.root.2=3) (rb : b.root.2=4) : Budget (slant (merge a b).cells) := by
  obtain ⟨x,y,z⟩ := dRows g m ra rb
  have h := diagonalSharp g m ra rb
  have v := diagonal g (by omega) (.inl ⟨ra,rb⟩)
  constructor <;> simp only [slant] <;> omega

theorem chargeTop {t : Tree} {s : Int} (g : Top t s) :
    ∃ x, Budget (regular t.cells x) := by
  obtain ⟨v,m,_,a,b,rfl,types⟩ := g
  obtain ⟨i,j,h,pa,pb,_,ma,_,mb,_,_⟩ := splitLarge v m
  cases h
  have r := reaches pa.1 (by omega)
  have q := reaches pb.1 mb
  have nd : (b.cells ++ a.cells).Nodup := v.2
  have nd' := List.perm_append_comm.nodup_iff.mp nd
  have back {n k : Nat} (c : Cap (a.cells ++ b.cells) n k) : Cap (merge a b).cells n k := by
    rcases c with ⟨u,w,y,z⟩
    simp only [List.countP_append] at *
    constructor <;> simp only [cells,List.countP_append] <;> omega
  rcases types with e|e
  · rcases e with ⟨p1,p2⟩|⟨p1,p2⟩|⟨p1,p2⟩
    · exact ⟨0,chargeA (back (bounds (s:=s) (.inl ⟨p1,p2,rfl,rfl⟩) nd' r q))⟩
    · have c := back (bounds (s:=s) (n:=7) (k:=1) (.inr (.inl ⟨p1,p2,rfl,rfl⟩)) nd' r q)
      exact ⟨1,chargeBC c (by decide) (by intro h; exact False.elim (Nat.not_le_of_gt (show 1 < 2 by decide) (Nat.le_trans h c.bottom)))⟩
    · have c := back (bounds (s:=s) (n:=7) (k:=2) (.inr (.inr ⟨p1,p2,rfl,rfl⟩)) nd' r q)
      exact ⟨1,chargeBC c (by decide) (lossC v m (by simp [p1]) (by simp [p2]))⟩
  · rcases e with ⟨p1,p2⟩|⟨p1,p2⟩|⟨p1,p2⟩
    · exact ⟨0,chargeA (bounds (s:=s) (.inl ⟨p1,p2,rfl,rfl⟩) nd q r)⟩
    · have c := bounds (s:=s) (n:=7) (k:=1) (.inr (.inl ⟨p1,p2,rfl,rfl⟩)) nd q r
      exact ⟨1,chargeBC c (by decide) (by intro h; exact False.elim (Nat.not_le_of_gt (show 1 < 2 by decide) (Nat.le_trans h c.bottom)))⟩
    · have c := bounds (s:=s) (n:=7) (k:=2) (.inr (.inr ⟨p1,p2,rfl,rfl⟩)) nd q r
      exact ⟨1,chargeBC c (by decide) (lossC v m (by simp [p2]) (by simp [p1]))⟩
#print axioms chargeTop
#print axioms chargeD
#print axioms Budget.add
end Hex.Bands
