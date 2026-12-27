import R010Factor
namespace Sweeps
open Classical
variable {k n : Nat}
abbrev Quad := Bool × Bool × Bool × Bool
def join (q : Quad) (s : X k) : X (k+4) :=
 fun i => if _h0 : i.val=0 then q.1 else if _h1 : i.val=1 then q.2.1 else if _h2 : i.val=2 then q.2.2.1
   else if _h3 : i.val=3 then q.2.2.2 else s ⟨i.val-4,by omega⟩
def quad (s : X (k+4)) : Quad := (s ⟨0,by omega⟩,s ⟨1,by omega⟩,s ⟨2,by omega⟩,s ⟨3,by omega⟩)
def tail (s : X (k+4)) : X k := fun i => s ⟨i.val+4,by omega⟩
@[simp] theorem join_quad (q : Quad) (s : X k) : quad (join q s) = q := by rfl
@[simp] theorem join_tail (q : Quad) (s : X k) : tail (join q s) = s := by
 funext i;simp [tail,join]
theorem rejoin (s : X (k+4)) : join (quad s) (tail s) = s := by
 funext i;unfold join quad tail
 split <;> first | (apply congrArg s;apply Fin.ext;dsimp;omega) | skip
 split <;> first | (apply congrArg s;apply Fin.ext;dsimp;omega) | skip
 split <;> first | (apply congrArg s;apply Fin.ext;dsimp;omega) | skip
 split <;> apply congrArg s <;> apply Fin.ext <;> dsimp <;> omega
theorem join_eq {x y : Quad} {s t : X k} (h : join x s = join y t) : x=y ∧ s=t := by
 exact ⟨by simpa using congrArg quad h,by simpa using congrArg tail h⟩

def tie4 (q : Quad) : Quad :=
 let (a,b,c,d) := q
 (a,bit a b c,bit b c d,d)
def pair4 (p b : Bool) : Quad := (false,b,b ^^ p,true)
def miss4 (p : Bool) : Quad := (false,p,p,true)
def tieMap (s : X (k+4)) := join (tie4 (quad s)) (tail s)
abbrev Index (k : Nat) := Bool × X k
def slots (i : Index k) (b : Bool) := join (pair4 i.1 b) i.2
def holes (i : Index k) := join (miss4 i.1) i.2

theorem collisions : ∀ x y : Quad, tie4 x = tie4 y → x ≠ y →
  ∃ p : Bool, (x=pair4 p false ∧ y=pair4 p true) ∨ (x=pair4 p true ∧ y=pair4 p false) := by
 rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩; revert a b c d e f g h;decide +kernel

def bank (k : Nat) : Bank (Index k) (tieMap (k:=k)) where
 slot := slots
 inj := by
   intro i a j b e
   obtain ⟨u,v⟩ := join_eq e
   have z : ∀ p a q b, pair4 p a = pair4 q b → p=q ∧ a=b := by decide +kernel
   have h := z _ _ _ _ u
   exact ⟨Prod.ext h.1 v,h.2⟩
 tie := by
   intro i
   have h : ∀ p, tie4 (pair4 p false) = tie4 (pair4 p true) := by decide +kernel
   simp [tieMap,slots,h]
 exactPairs := by
   intro x y e ne
   obtain ⟨u,v⟩ := join_eq e
   have n : quad x ≠ quad y := by
     intro eq;apply ne
     exact (rejoin x).symm.trans (by rw [eq,v,rejoin])
   obtain ⟨p,he⟩ := collisions _ _ u n
   refine ⟨(p,tail y),?_⟩
   have hx : ∀ b, quad x = pair4 p b → x = slots (p,tail y) b :=
      fun b h => (rejoin x).symm.trans (by rw [h,v];rfl)
   have hy : ∀ b, quad y = pair4 p b → y = slots (p,tail y) b :=
      fun b h => (rejoin y).symm.trans (by rw [h];rfl)
   rcases he with h|h
   · exact Or.inl ⟨hx _ h.1,hy _ h.2⟩
   exact Or.inr ⟨hx _ h.1,hy _ h.2⟩
 hole := holes
 disjoint := by
   intro i j e
   obtain ⟨u,v⟩ := join_eq e
   exact Prod.ext (congrArg (fun q : Quad => q.2.1) u) v
 missing := by
   intro i x e
   have miss : ∀ a p, tie4 a ≠ miss4 p := by rintro ⟨a,b,c,d⟩;revert a b c d;decide +kernel
   exact miss _ _ (join_eq e).1
 first := (false,one)
 second := (true,one)
 distinct := by simp
end Sweeps
