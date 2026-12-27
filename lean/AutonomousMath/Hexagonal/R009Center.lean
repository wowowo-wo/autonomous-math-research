import R009Play
namespace Hex
open Tree

def neighborhood (x : V) := (cross x).flatMap cross
def zone (i : D) := (neighborhood (0,0) ++ neighborhood (off i)).eraseDups

theorem clipped : ∀ i : D, ((zone i).filter fun z => decide (-1 ≤ z.1)).length ≤ 21 ∧
    ((zone i).filter fun z => decide (z.1 ≤ 1)).length ≤ 21 ∧
    ((zone i).filter fun z => decide (-1 ≤ z.2)).length ≤ 21 ∧
    ((zone i).filter fun z => decide (z.2 ≤ 1)).length ≤ 21 := by decide +kernel

def Tree.halo (t : Tree) := t.kids.flatMap star ++ [t.root]
theorem halo_sub (t : Tree) : t.halo.Sublist t.cells := by
  induction t with
  | seed => simp [halo,root,kids,cells]
  | merge a b ia _ =>
    simp only [halo,kids,List.flatMap_cons,List.append_assoc,root,cells]
    exact b.star_sub.append ia
theorem star_len (t : Tree) : t.star.length = t.degree + 1 := by simp [star,degree]

theorem halo_size {t : Tree} (h : t.Built) (big : 15 ≤ t.mass) (d : t.degree = 4) :
    11 ≤ t.halo.length := by
  obtain ⟨a,b,c,f,e,m1,m2,m3,_⟩ := halfChildren h big d
  have aux (u : Tree) (s : u ∈ t.kids) (n : Nat) (v : 2^n < u.mass) : n < u.degree := by
    apply Nat.lt_of_not_ge; intro bad
    exact Nat.not_lt_of_ge (low_degree (child h.1 s).1 bad) v
  have h1 := aux a (by simp [e]) 2 (by omega)
  have h2 := aux b (by simp [e]) 1 (by omega)
  have h3 := aux c (by simp [e]) 0 (by omega)
  simp only [halo,e,List.flatMap_cons,List.flatMap_nil,List.length_append,star_len,
    List.length_singleton,List.length_nil]
  omega

theorem root_cross (p u) : sub u p ∈ cross (sub u p) := List.mem_cons_self
theorem step_cross {p u v} (e : Adj u v) : sub v p ∈ cross (sub u p) := by
  apply List.mem_cons.mpr
  refine Or.inr (List.mem_map.mpr ⟨_,e,?_⟩)
  apply Prod.ext <;> simp [sub,add] <;> omega
theorem star_mem {p : V} {t : Tree} (h : t.legal) {x} (e : x ∈ t.star) :
    sub x p ∈ cross (sub t.root p) := by
  rcases List.mem_append.mp e with e|e
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp e
    exact step_cross (child h hb).2
  · rw [List.mem_singleton.mp e];exact root_cross _ _
theorem halo_mem {p : V} {t : Tree} (h : t.legal) {x} (e : x ∈ t.halo) :
    sub x p ∈ neighborhood (sub t.root p) := by
  apply List.mem_flatMap.mpr
  rcases List.mem_append.mp e with e|e
  · obtain ⟨b,hb,u⟩ := List.mem_flatMap.mp e
    obtain ⟨valid,a⟩ := child h hb
    exact ⟨_,step_cross a,star_mem valid u⟩
  rw [List.mem_singleton.mp e]
  exact ⟨_,root_cross _ _,root_cross _ _⟩

def Fits (w h : Nat) (p : V) := 0 ≤ p.1 ∧ p.1 < w ∧ 0 ≤ p.2 ∧ p.2 < h
def Interior (w h : Nat) (p : V) := 2 ≤ p.1 ∧ p.1+2 < w ∧ 2 ≤ p.2 ∧ p.2+2 < h
theorem margin {w h : Nat} {p : V} {l : List V} {i : D} (n : l.Nodup) (g : 22 ≤ l.length)
    (fit : ∀ x ∈ l, Fits w h x) (c : ∀ x ∈ l, sub x p ∈ zone i) : Interior w h p := by
  have aux (f : V → Bool) (b : ((zone i).filter f).length ≤ 21) :
      ¬ ∀ x ∈ l, f (sub x p) = true := by
    intro bad
    have e := count (m:=(zone i).filter f) (p:=p) n
      (fun x hx => List.mem_filter.mpr ⟨c x hx,bad x hx⟩)
    omega
  obtain ⟨a,b,d,e⟩ := clipped i
  refine ⟨?_,?_,?_,?_⟩
  · apply Int.le_of_not_gt;intro bad;apply aux _ a;intro x hx
    have r := fit x hx;unfold Fits at r;simp [sub];apply decide_eq_true;omega
  · apply Int.lt_of_not_ge;intro bad;apply aux _ b;intro x hx
    have r := fit x hx;unfold Fits at r;simp [sub];apply decide_eq_true;omega
  · apply Int.le_of_not_gt;intro bad;apply aux _ d;intro x hx
    have r := fit x hx;unfold Fits at r;simp [sub];apply decide_eq_true;omega
  · apply Int.lt_of_not_ge;intro bad;apply aux _ e;intro x hx
    have r := fit x hx;unfold Fits at r;simp [sub];apply decide_eq_true;omega

theorem center_pair {a b : Tree} {w h : Nat} (ha : a.Built) (hb : b.Built)
    (sa : 15 ≤ a.mass) (sb : 15 ≤ b.mass) (da : a.degree = 4) (db : b.degree = 4)
    (adj : Adj a.root b.root) (dis : (a.cells ++ b.cells).Nodup)
    (fit : ∀ x ∈ a.cells ++ b.cells, Fits w h x) :
    Interior w h a.root := by
  have w1 := halo_size ha sa da
  have w2 := halo_size hb sb db
  obtain ⟨i,ei⟩ := direction adj
  have ss := (halo_sub a).append (halo_sub b)
  refine margin (i:=i) (List.Nodup.sublist ss dis) (by rw [List.length_append];omega)
    (fun x hx => fit x (ss.subset hx)) ?_
  intro x hx
  apply List.mem_eraseDups.mpr
  rcases List.mem_append.mp hx with u|u
  · apply List.mem_append_left
    simpa only [sub,Int.sub_self] using halo_mem (p:=a.root) ha.1 u
  · apply List.mem_append_right
    rw [← ei]
    exact halo_mem hb.1 u

theorem adj_symm {p q : V} (e : Adj p q) : Adj q p := by
  simp [Adj,dirs,sub] at *
  omega

theorem centers {w h : Nat} {t : Tree} (valid : t.Built) (big : 31 ≤ t.mass)
    (fit : ∀ x ∈ t.cells, Fits w h x) :
    ∃ a b, t = merge a b ∧ a.Built ∧ b.Built ∧ Adj a.root b.root ∧
      a.mass = 16 ∧ 15 ≤ b.mass ∧ b.mass ≤ 16 ∧ a.degree = 4 ∧ b.degree = 4 ∧
      Interior w h a.root ∧ Interior w h b.root := by
  obtain ⟨a,b,rfl,ha,hb,e,sa,sb,ub,da,db⟩ := splitLarge valid big
  have perm := List.perm_append_comm (l₁:=b.cells) (l₂:=a.cells)
  have s : 15 ≤ a.mass := by omega
  exact ⟨a,b,rfl,ha,hb,e,sa,sb,ub,da,db,
    center_pair ha hb s sb da db e (perm.nodup valid.2) (fun x hx => fit x (perm.mem_iff.mpr hx)),
    center_pair hb ha sb s db da (adj_symm e) valid.2 fit⟩

theorem width_five {w : Nat} {t : Tree} (valid : t.Built) (big : 31 ≤ t.mass)
    (fit : ∀ x ∈ t.cells, Fits w 5 x) :
    ∃ a b, t = merge a b ∧ a.root.2 = 2 ∧ b.root.2 = 2 ∧
      (a.root.1 = b.root.1 + 1 ∨ b.root.1 = a.root.1 + 1) := by
  obtain ⟨a,b,rfl,_,_,e,_,_,_,_,_,i,j⟩ := centers valid big fit
  unfold Interior at *
  simp [Adj,sub,dirs] at e
  exact ⟨_,_,rfl,by omega,by omega,by omega⟩
end Hex
