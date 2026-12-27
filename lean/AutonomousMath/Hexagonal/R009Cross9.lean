import R009Middle9
namespace Hex.Bands
open Tree
def down : List V := [(0,1),(-1,1)]
def up : List V := [(0,-1),(1,-1)]
theorem shortStencil : (stencil down).length ≤ 12 ∧ (stencil up).length ≤ 12 :=
  by decide +kernel

theorem limit {a b c : Tree} (g : (merge a b).Built) (da : a.degree=4) (db : b.degree=4)
    (e : c ∈ a.kids) {l : List V} (sz : (stencil l).length ≤ 12)
    (u : sub b.root a.root ∈ l) (v : sub c.root a.root ∈ l) : c.mass ≤ 4 := by
  have aux : ∀ ts : List Tree, c ∈ ts → c.degree ≤ more l a.root ts := by
    intro ts
    induction ts with
    | nil => simp
    | cons y ts ih =>
      simp only [more,List.map_cons,List.sum_cons,List.mem_cons]
      rintro (rfl|w)
      · simp [bonus,v]
      · exact Nat.le_add_left_of_le (ih w)
  have k := Nat.le_trans (extra g l) sz
  have j : (merge a b).degree = a.degree + 1 := rfl
  have w : more l (merge a b).root (merge a b).kids = b.degree + more l a.root a.kids := by
    simp [more,kids,root,bonus,u]
  rw [j,w] at k
  have := aux _ e
  exact low_degree (child g.1.1 e).1 (n:=2) (by omega)

theorem nearer {a b : Tree} (g : (merge a b).Built) (m : 31 ≤ (merge a b).mass)
    (r : a.root.2=3 ∧ b.root.2=4 ∨ a.root.2=4 ∧ b.root.2=3)
    (x : V) (hx : x ∈ a.cells) :
    (a.root.2=3 → x.2 < 7) ∧ (a.root.2=4 → 0 < x.2) := by
  obtain ⟨i,j,eq,pa,_,ad,ma,_,_,da,db⟩ := splitLarge g m
  cases eq
  obtain ⟨t,u,v,w,d,mt,mu,mv,mw⟩ := halfChildren pa (by omega) da
  rw [childCells] at hx
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨c,e,hc⟩ := List.mem_flatMap.mp h
    obtain ⟨gc,ac⟩ := child pa.1 e
    have size : c.mass ≤ 8 := by
      simp only [d,List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl|rfl|rfl <;> omega
    have y := (bounded gc (d:=3) (by omega) _ hc).2.1
    have step (p q : V) (adj : Adj p q) :
        (p.2-1 ≤ q.2 ∧ q.2 ≤ p.2+1) ∧
        (p.2 < q.2 → sub q p ∈ down) ∧ (q.2 < p.2 → sub q p ∈ up) := by
      simp [Adj,dirs,sub,down,up] at adj ⊢
      omega
    have s := step _ _ ad
    have k := step _ _ ac
    constructor
    · intro ra
      by_cases cc : a.root.2 < c.root.2
      · have n := limit g da db e shortStencil.1 (s.2.1 (by omega)) (k.2.1 cc)
        have := (bounded gc (d:=2) (by omega) _ hc).2.1
        omega
      omega
    · intro ra
      by_cases cc : c.root.2 < a.root.2
      · have n := limit g da db e shortStencil.2 (s.2.2 (by omega)) (k.2.2 cc)
        have := (bounded gc (d:=2) (by omega) _ hc).2.1
        omega
      omega
  · rw [List.mem_singleton.mp h];omega

theorem swap {a b : Tree} (g : (merge a b).Built) (m : (merge a b).mass=32) :
    (merge b a).Built := by
  obtain ⟨i,j,eq,pa,pb,ad,ma,_,_,_,_⟩ := splitLarge g (by omega)
  cases eq
  rw [merge_mass] at m
  refine ⟨⟨pb.1,pa.1,?_,by omega⟩,?_⟩
  · simp [Adj,dirs,sub] at ad ⊢
    omega
  · exact List.perm_append_comm.nodup_iff.mp g.2
#print axioms nearer
#print axioms swap

theorem dRows {a b : Tree} (g : (merge a b).Built) (m : (merge a b).mass=32)
    (ra : a.root.2=3) (rb : b.root.2=4) :
    (merge a b).cells.countP (onRow 0) ≤ 5 ∧
    (merge a b).cells.countP (onRow 8) ≤ 1 ∧
    (merge a b).cells.countP low ≤ 5 := by
  obtain ⟨i,j,eq,pa,pb,_,ma,_,mb,_,db⟩ := splitLarge g (by omega)
  cases eq
  have rev := swap g m
  have mr : 31 ≤ (merge b a).mass := by rw [merge_mass] at m ⊢; omega
  have al : a.cells.countP low = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    have := (nearer g (by omega) (.inl ⟨ra,rb⟩) x hx).1 ra
    simp [low];omega
  have bz : b.cells.countP (onRow 0) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    have := (nearer rev mr (.inr ⟨rb,ra⟩) x hx).2 rb
    simp [onRow];omega
  have az : a.cells.countP (onRow 0) ≤ 5 := by
    obtain ⟨z,_,hz⟩ := one_tip pa.1 (d:=3) (by omega)
    rw [List.countP_eq_length_filter]
    have n : (z :: line a.root.1 0 4).length = 5 := by simp [line]
    rw [← n]
    apply List.Nodup.length_le_of_subset (pa.2.filter _)
    intro p hp
    obtain ⟨hx,w⟩ := List.mem_filter.mp hp
    simp [onRow] at w
    by_cases e : p=z
    · exact List.mem_cons.mpr (.inl e)
    have h := hz p hx e
    unfold near at h
    exact List.mem_cons.mpr (.inr (inside w (by omega) (by omega)))
  have af := (lowerRow pa.2 (reaches pa.1 (by omega)) (by omega)).1
  have be := edge4 pb mb rb
  rw [← (parts _).2] at be
  have bl := mid_bound pb (by rw [merge_mass] at m;omega) mb db (.inr rb)
  simp [rb] at bl
  simp only [cells,List.countP_append]
  omega
#print axioms dRows
end Hex.Bands
