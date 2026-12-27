import R007Hidden
namespace Hidden
variable {V : Type}
structure Arena (V : Type) where
 vs : List V
 every : ∀ x, x ∈ vs
 adj : V → V → Prop
 loopless : ∀ v, ¬adj v v
 symm : ∀ {x y}, adj x y → adj y x
 catchAt : V → V → Prop

variable (G : Arena V)
def Mobile := ∀ v, ∃ u, G.adj v u
def Step (x y : V) := x = y ∨ G.adj x y

-- Win h c r includes the option of passing one's turn.
def Win : Nat → V → V → Prop
 | 0, c,r => G.catchAt c r
 | h+1,c,r => Win h c r ∨ ∃ y, Step G c y ∧
     (G.catchAt y r ∨ ∀ s, Step G r s → Win h y s)

theorem winMono {h k : Nat} (le : h ≤ k) {c r : V}
    (w : Win G h c r) : Win G k c r := by
 induction le with
 | refl => exact w
 | step _ ih => rw [Win];exact Or.inl ih

theorem boundList {P : V → Nat → Prop}
    (mono : ∀ x h k, h ≤ k → P x h → P x k)
    (l : List V) (ex : ∀ x ∈ l, ∃ h, P x h) :
    ∃ k, ∀ x ∈ l, P x k := by
 induction l with
 | nil => exact ⟨0,by simp⟩
 | cons x xs ih =>
   obtain ⟨h,hh⟩ := ex x (by simp)
   obtain ⟨k,hk⟩ := ih (fun y hy => ex y (List.mem_cons_of_mem _ hy))
   refine ⟨h+k,?_⟩
   intro z hz
   rcases List.mem_cons.mp hz with rfl|hz
   · exact mono _ h _ (by omega) hh
   · exact mono _ k _ (by omega) (hk z hz)

def Full := ∃ c, ∀ r, ∃ k, Win G k c r

def Walk : V → Word V → V → Prop
 | x, [], y => x=y
 | x, (u,v)::w,y => x=u ∧ G.adj u v ∧ Walk v w y

theorem cat {x y z : V} {a b : Word V}
    (ha : Walk G x a y) (hb : Walk G y b z) : Walk G x (a++b) z := by
 induction a generalizing x with
 | nil => change x=y at ha; subst x;exact hb
 | cons e a ih =>
   rcases e with ⟨u,v⟩
   obtain ⟨eq,h,h'⟩ := ha
   exact ⟨eq,h,ih h'⟩

theorem reverseWalk {x y : V} {a : Word V} (h : Walk G x a y) : Walk G y (back a) x := by
 induction a generalizing x with
 | nil => exact Eq.symm (show x=y from h)
 | cons e a ih =>
   rcases e with ⟨u,v⟩
   obtain ⟨eq,h,h'⟩ := h
   simp only [back,List.reverse_cons,List.map_append,List.map_singleton,flip]
   exact cat G (ih h') (show Walk G v [(v,u)] x from ⟨rfl,G.symm h,eq.symm⟩)

def Route (o : V) (w : Word V) := w ≠ [] ∧ ∃ z, Walk G o w z
def Loop (o : V) (w : Word V) := Walk G o w o
theorem Loop.cat {G : Arena V} {o : V} {a b : Word V}
   (ha : Loop G o a) (hb : Loop G o b) : Loop G o (a++b) := Hidden.cat G ha hb
theorem Loop.rev {G : Arena V} {o : V} {a : Word V}
   (ha : Loop G o a) : Loop G o (back a) := reverseWalk G ha
theorem outBack {o z : V} {w : Word V} (h : Walk G o w z) : Loop G o (roundTrip w) :=
 cat G h (reverseWalk G h)

-- A deterministic robber strategy on observed edge histories. The public
-- program and the robber's own private tape can be fixed beforehand.
structure Response where
 atH : Word V → V
 legal : ∀ h e, Step G (atH h) (atH (h++[e]))

def Safe (R : Response G) : V → Word V → Word V → Prop
 | c,h,[] => ¬G.catchAt c (R.atH h)
 | c,h,e::w => ¬G.catchAt c (R.atH h) ∧ ¬G.catchAt e.2 (R.atH h) ∧
   Safe R e.2 (h++[e]) w

theorem past {R : Response G} {c z : V} {h a b : Word V}
    (path : Walk G c a z) (safe : Safe G R c h (a++b)) : Safe G R z (h++a) b := by
 induction a generalizing c h with
 | nil => change c=z at path;subst c;simpa using safe
 | cons e a ih =>
   obtain ⟨u,v⟩ := e
   obtain ⟨_,_,rest⟩ := path
   simpa using ih rest safe.2.2

theorem before {R : Response G} {c : V} {h a b : Word V}
    (safe : Safe G R c h (a++b)) : Safe G R c h a := by
 induction a generalizing c h with
 | nil =>
   cases b with
   | nil => exact safe
   | cons _ _ => exact safe.1
 | cons e a ih => exact ⟨safe.1,safe.2.1,ih safe.2.2⟩
end Hidden
