import R007Paths
namespace Hidden
open Classical
variable {V : Type} (G : Arena V)

theorem roundRoute {o : V} {w : Word V} (hw : Route G o w) : Loop G o (roundTrip w) := by
 obtain ⟨_,z,h⟩ := hw;exact outBack G h
theorem shapeValid {o : V} {ws : List (Word V)}
    (good : ∀ w ∈ ws, Route G o w) :
    Loop G o (program ws) ∧ ∃ a, Loop G o a ∧ program ws = a ++ back a := by
 induction ws with
 | nil => exact ⟨rfl,[],rfl,rfl⟩
 | cons w ws ih =>
   have lp := (ih (fun x hx => good x (List.mem_cons_of_mem _ hx))).1
   have lq := lp.cat (roundRoute G (good w (by simp)))
   exact ⟨lq.cat lq.rev,_,lq,rfl⟩

theorem suffixValid {o : V} {ws : List (Word V)}
    (good : ∀ w ∈ ws, Route G o w) {w : Word V} (hw : w ∈ ws) :
    ∃ p a, Loop G o p ∧ Loop G o a ∧ program ws = p ++ roundTrip w ++ a ++ back a := by
 induction ws with
 | nil => simp at hw
 | cons x xs ih =>
   have g := fun y (hy : y ∈ xs) => good y (List.mem_cons_of_mem _ hy)
   obtain ⟨l,a,la,ha⟩ := shapeValid G g
   have lx := roundRoute G (good x (by simp))
   rw [unfoldProgram]
   rcases List.mem_cons.mp hw with rfl|h
   · exact ⟨_,a,l.cat lx,la,by simp [ha]⟩
   · obtain ⟨p,b,lp,lb,he⟩ := ih g h
     exact ⟨_,b,((l.cat lx).cat lx).cat lp,lb,by simp [he]⟩

-- A copy of q is traversed to the end of block b, then back to the
-- beginning of b, then all the way to the end of q. Each reversal is at o.
def Trial (o : V) (q seen : Word V) :=
 ∃ a b c, Loop G o a ∧ Loop G o b ∧ Loop G o c ∧ b ≠ [] ∧
     q = a ++ b ++ c ∧ seen = a ++ b ++ back b ++ b ++ c

theorem Trial.valid {G : Arena V} {o : V} {q seen : Word V}
    (h : Trial G o q seen) : Loop G o q ∧ Loop G o seen ∧ q ≠ [] ∧
       seen.length ≤ 3*q.length := by
 obtain ⟨a,b,c,la,lb,lc,hb,rfl,rfl⟩ := h
 exact ⟨(la.cat lb).cat lc, ((((la.cat lb).cat lb.rev).cat lb).cat lc),
    by simp [hb],by simp [back];omega⟩

theorem selectable {o : V} {ws : List (Word V)}
    (good : ∀ w ∈ ws, Route G o w) {w : Word V} (hw : w ∈ ws) :
    ∃ seen, Trial G o (program ws) seen ∧ ∃ rest, seen = program ws ++ w ++ rest := by
 obtain ⟨p,a,lp,la,hq⟩ := suffixValid G good hw
 have lt := roundRoute G (good w hw)
 have hn := (good w hw).1
 let b := roundTrip w ++ a
 refine ⟨p ++ b ++ back b ++ b ++ back a,⟨p,b,back a,lp,lt.cat la,la.rev,?_,?_,rfl⟩,
        back w ++ b ++ back a,?_⟩
 · simp [b,roundTrip,hn]
 · simp [b,hq]
 · rw [hq]; simp [b,roundTrip]

structure Device (origin : V) where
 start : V
 entry : G.adj start origin
 q : Word V
 menu : List (Word V)
 nonempty : menu ≠ []
 legal : ∀ w ∈ menu, Trial G origin q w

def Hits {o : V} (D : Device G o) :=
 ∀ R : Response G, ∀ h : Word V, ∃ w ∈ D.menu, ¬Safe G R o h w

theorem device (mob : Mobile G) (win : Full G) :
    ∃ o, ∃ D : Device G o, Hits G D := by
 obtain ⟨o,ho⟩ := win
 obtain ⟨a,ha⟩ := mob o
 obtain ⟨k,hk⟩ := boundList (P := fun r k => Win G k o r)
    (fun _ _ _ le => winMono G le) G.vs (fun x _ => ho x)
 let ws := plans G (k+1) o
 have good : ∀ w ∈ ws, Route G o w := by
   intro w hw; obtain ⟨len,walk⟩ := allPlans G hw
   exact ⟨by intro h;rw [h] at len;contradiction,walk⟩
 have ex : ∀ w, ∃ s, w ∈ ws → Trial G o (program ws) s ∧ ∃ z, s = program ws ++ w ++ z := by
   intro w
   by_cases h : w ∈ ws
   · obtain ⟨s,hs⟩ := selectable G good h;exact ⟨s,fun _ => hs⟩
   · exact ⟨[],fun he => False.elim (h he)⟩
 let f := fun w => (ex w).choose
 have hf := fun w => (ex w).choose_spec
 have ne : ws.map f ≠ [] := by
   obtain ⟨u,hu⟩ := available G mob (k+1) o
   have hm : f u ∈ ws.map f := List.mem_map.mpr ⟨_,hu,rfl⟩
   intro h;rw [h] at hm;contradiction
 have ok : ∀ w ∈ ws.map f, Trial G o (program ws) w := by
   intro w hw
   obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
   exact (hf u hu).1
 refine ⟨o,⟨a,G.symm ha,program ws,ws.map f,ne,ok⟩,?_⟩
 intro R h
 have all := hk (R.atH (h++program ws)) (G.every _)
 obtain ⟨w,hw,fail⟩ := strike G mob R (winMono G (Nat.le_succ _) all)
 refine ⟨f w,List.mem_map.mpr ⟨w,hw,rfl⟩,?_⟩
 obtain ⟨z,hz⟩ := (hf w hw).2
 change f w = _ at hz
 rw [hz,List.append_assoc]
 intro hsafe
 exact fail (before G (past G (shapeValid G good).1 hsafe))
end Hidden
