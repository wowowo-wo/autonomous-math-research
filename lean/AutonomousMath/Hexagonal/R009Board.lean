import R009Center
namespace Hex
open Tree

def col (h x : Nat) : List V := (List.range h).map (fun (y : Nat) => ((x:Int),(y:Int)))
def HP (h w : Nat) := (List.range w).flatMap (col h)
def shift (n : Nat) (p : V) : V := (n+p.1,p.2)

theorem hp_add (h a b : Nat) :
    HP h (a+b) = HP h a ++ (HP h b).map (shift a) := by
  unfold HP
  rw [List.range_add,List.flatMap_append,List.flatMap_map,List.map_flatMap]
  simp [col,shift,Function.comp_def]

theorem hp_mem {h w p} (e : p ∈ HP h w) : Fits w h p := by
  obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp e
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp e
  simp only [List.mem_range] at hx hy
  unfold Fits;dsimp;omega

theorem hp_size (h w : Nat) : (HP h w).length = w*h := by
  induction w with
  | zero => simp [HP]
  | succ w ih =>
    rw [hp_add,List.length_append,List.length_map,ih,Nat.succ_mul]
    simp [HP,col,List.range_succ]

theorem hp_nd (h w : Nat) : (HP h w).Nodup := by
  induction w with
  | zero => simp [HP]
  | succ w ih =>
    have e : HP h (w+1) = HP h w ++ col h w := by simp [HP,List.range_succ]
    rw [e,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · unfold col List.Nodup
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro a b _ _ ne
      intro eq
      have := congrArg Prod.snd eq
      dsimp at this; omega
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      have a := (hp_mem hx).2.1
      intro eq;rw [eq] at a;dsimp at a;omega

def Tree.slide (n : Nat) : Tree → Tree
  | seed p => seed (shift n p)
  | merge a b => merge (a.slide n) (b.slide n)
theorem slid (n : Nat) (a : Tree) :
    (a.slide n).cells = a.cells.map (shift n) ∧
    (a.slide n).root = shift n a.root ∧
    (a.legal → (a.slide n).legal) := by
  induction a with
  | seed => exact ⟨rfl,rfl,fun _ => trivial⟩
  | merge a b ia ib =>
    simp only [slide,cells,root,List.map_append,ia.1,ib.1,ia.2.1,legal]
    refine ⟨trivial,trivial,?_⟩
    rintro ⟨ha,hb,e,w⟩
    refine ⟨ia.2.2 ha,ib.2.2 hb,?_,?_⟩
    · unfold Adj
      rw [ib.2.1,show sub (shift n b.root) (shift n a.root) = sub b.root a.root by
        apply Prod.ext <;> simp [shift,sub] <;> omega]
      exact e
    · simpa only [mass,ia.1,ib.1,List.length_map] using w

def Attain (h w k : Nat) := ∃ t, Play (HP h w) t ∧ t.length = k

theorem collapse {board t a} (h : Tree.legal a) (p : Play board (a.cells.map seed ++ t)) :
    Play board (a :: t) := by
  induction a generalizing t with
  | seed => exact p
  | merge a b ia ib =>
    simp only [cells,List.map_append,List.append_assoc] at p
    have q := ib h.2.1 p
    have v := ia h.1 (Play.reorder q List.perm_middle.symm)
    exact Play.move (Play.reorder v (List.Perm.swap b a _)) h.2.2.1 h.2.2.2

theorem compactForest {board} {l t : List Tree} (ok : ∀ u ∈ l, u.legal)
    (p : Play board ((support l).map seed ++ t)) : Play board (l ++ t) := by
  induction l generalizing t with
  | nil => exact p
  | cons a l ih =>
    simp only [support,List.flatMap_cons,List.map_append,List.append_assoc] at p
    have h := collapse (ok a (by simp)) p
    have q := ih (fun b hb => ok b (by simp [hb])) (Play.reorder h List.perm_middle.symm)
    exact Play.reorder q List.perm_middle

theorem realize {board} {l : List Tree} (ok : ∀ u ∈ l, u.legal) (e : (support l).Perm board) :
    Play board l := by
  have h := compactForest (t:=[]) (board:=board) ok (by
    rw [List.append_nil]
    exact Play.reorder Play.start (e.symm.map seed))
  simpa using h

theorem combine {h w n a b} (x : Attain h w a) (y : Attain h n b) :
    Attain h (w+n) (a+b) := by
  obtain ⟨s,p,rfl⟩ := x
  obtain ⟨t,q,rfl⟩ := y
  let v := t.map (fun c => c.slide w)
  refine ⟨s ++ v,realize ?_ ?_,by simp [v]⟩
  · intro u hu
    rcases List.mem_append.mp hu with m|m
    · exact actual p u m
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
    exact (slid _ _).2.2 (actual q c hc)
  · have e : support v = (support t).map (shift w) := by
      simp only [v,support,List.flatMap_map,List.map_flatMap,fun z => (slid w z).1]
    rw [hp_add,show support (s++v) = support s ++ support v by simp [support,List.flatMap_append],e]
    exact (conserve p).append ((conserve q).map _)

def Tree.check : Tree → Bool
  | seed _ => true
  | merge a b => a.check && b.check && decide (sub b.root a.root ∈ dirs) && decide (b.mass ≤ a.mass)

theorem check_ok {a : Tree} (e : a.check = true) : a.legal := by
  induction a with
  | seed => trivial
  | merge a b ia ib =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨ia e.1.1.1,ib e.1.1.2,e.1.2,e.2⟩

theorem byForest {h w k} (l : List Tree)
    (ok : l.all Tree.check = true ∧ (support l).Perm (HP h w) ∧ l.length = k) : Attain h w k :=
  ⟨l,realize (fun t ht => check_ok (List.all_eq_true.mp ok.1 t ht)) ok.2.1,ok.2.2⟩
end Hex
