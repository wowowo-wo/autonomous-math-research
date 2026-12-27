import R009Hex
namespace Hex.Tree

def bonus (l : List V) (p : V) (t : Tree) := if sub t.root p ∈ l then t.degree else 0
def more (l : List V) (p : V) (ts : List Tree) := (ts.map (bonus l p)).sum
theorem picked (l p) (t : Tree) : (pick l p t).length = bonus l p t + 1 := by
  simp only [pick,bonus]
  split <;> simp [star,degree]

theorem listSize (l p) (ts : List Tree) :
    (ts.flatMap (pick l p)).length = more l p ts + ts.length := by
  induction ts with
  | nil => simp [more]
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.length_append,picked,ih,List.length_cons]
    simp only [more,List.map_cons,List.sum_cons];omega

theorem extra {t : Tree} (h : t.Built) (l) :
    more l t.root t.kids + t.degree + 1 ≤ (stencil l).length := by
  simpa only [chosen,List.length_append,List.length_singleton,listSize,degree] using chosen_count h l

theorem pairDegree {t c : Tree} (h : t.Built) (hc : c ∈ t.kids) :
    c.degree + t.degree ≤ 9 := by
  obtain ⟨i,eq⟩ := direction (child h.1 hc).2
  have b := Nat.le_trans (extra h [off i]) (single i)
  have aux : ∀ l : List Tree, c ∈ l → c.degree ≤ more [off i] t.root l := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      simp only [more,List.map_cons,List.sum_cons,List.mem_cons]
      rintro (rfl|e)
      · simp [bonus,eq]
      · exact Nat.le_add_left_of_le (ih e)
  have := aux _ hc
  omega

theorem children4 {t a b c d : Tree} {l} (h : t.Built) (e : t.kids = a::b::c::d::l) :
    a.degree+b.degree+c.degree+d.degree+t.degree ≤ 16 := by
  obtain ⟨i,ei⟩ := direction (child h.1 (show a ∈ t.kids by simp [e])).2
  obtain ⟨j,ej⟩ := direction (child h.1 (show b ∈ t.kids by simp [e])).2
  obtain ⟨k,ek⟩ := direction (child h.1 (show c ∈ t.kids by simp [e])).2
  obtain ⟨m,em⟩ := direction (child h.1 (show d ∈ t.kids by simp [e])).2
  have bound := Nat.le_trans (extra h _) (four i j k m)
  simp only [more,e,List.map_cons,List.sum_cons,bonus,ei,ej,ek,em,List.mem_cons,
    true_or,or_true,ite_true] at bound
  omega

def wt (l : List Tree) := (l.map mass).sum
def Ordered : List Tree → Prop
  | [] => True
  | t::ts => t.mass ≤ wt ts + 1 ∧ Ordered ts

theorem total (t : Tree) : t.mass = wt t.kids + 1 := by
  induction t with
  | seed => simp [mass,cells,kids,wt]
  | merge a b ia _ =>
    simp only [mass,cells,List.length_append] at ia ⊢
    simp only [wt,kids,List.map_cons,List.sum_cons,mass] at ia ⊢;omega

theorem serial {t : Tree} (h : t.legal) : Ordered t.kids := by
  induction t with
  | seed => trivial
  | merge a b ih _ =>
    exact ⟨by rw [← total]; exact h.2.2.2,ih h.1⟩

theorem sixList {l : List Tree} (e : l.length = 6) : ∃ a b c d f g, l = [a,b,c,d,f,g] := by
  obtain _|⟨a,l⟩ := l <;> simp only [List.length_nil,List.length_cons] at e
  · omega
  obtain _|⟨b,l⟩ := l <;> simp only [List.length_nil,List.length_cons] at e
  · omega
  obtain _|⟨c,l⟩ := l <;> simp only [List.length_nil,List.length_cons] at e
  · omega
  obtain _|⟨d,l⟩ := l <;> simp only [List.length_nil,List.length_cons] at e
  · omega
  obtain _|⟨f,l⟩ := l <;> simp only [List.length_nil,List.length_cons] at e
  · omega
  obtain _|⟨g,l⟩ := l <;> simp only [List.length_nil,List.length_cons] at e
  · omega
  have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst l; exact ⟨_,_,_,_,_,_,rfl⟩

theorem sixSmall {t : Tree} (h : t.Built) (hd : t.degree = 6) : t.mass ≤ 30 := by
  obtain ⟨a,b,c,d,f,g,e⟩ := sixList hd
  have w := children4 h e
  have M := total t
  have S := serial h.1
  have bound (u : Tree) (hu : u ∈ t.kids) : u.mass ≤ 8 := by
    have := pairDegree h hu
    exact low_degree (child h.1 hu).1 (n:=3) (by omega)
  have aa := bound a (by simp [e])
  have bb := bound b (by simp [e])
  have cc := bound c (by simp [e])
  simp only [e,Ordered,wt,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at M S
  apply Nat.le_of_not_gt; intro bad
  have l1 (u : Tree) (hu : u ∈ t.kids) (v : 4 < u.mass) : 3 ≤ u.degree := by
    apply Nat.le_of_not_gt; intro ex
    have := low_degree (child h.1 hu).1 (n:=2) (by omega)
    omega
  have da := l1 a (by simp [e]) (by omega)
  have db := l1 b (by simp [e]) (by omega)
  have dc := l1 c (by simp [e]) (by omega)
  by_cases q : d.degree ≤ 1
  · have := low_degree (child h.1 (show d ∈ t.kids by simp [e])).1 (n:=1) q
    omega
  omega


theorem maximum {t : Tree} (h : t.Built) : t.mass ≤ 32 := by
  have d := degree_six h
  by_cases q : t.degree = 6
  · exact Nat.le_trans (sixSmall h q) (by decide)
  exact low_degree h.1 (n:=5) (by omega)

theorem merge_built {a b : Tree} (h : (merge a b).Built) : a.Built ∧ b.Built := by
  have e := h.2
  simp only [cells,List.nodup_append] at e
  exact ⟨⟨h.1.1,e.2.1⟩,⟨h.1.2.1,e.1⟩⟩

theorem bigDegree {t : Tree} (h : t.Built) (g : 31 ≤ t.mass) : t.degree = 5 := by
  have := degree_six h
  by_cases e : t.degree = 6
  · have := sixSmall h e
    omega
  by_cases d : t.degree ≤ 4
  · have := low_degree h.1 d
    omega
  omega

theorem splitLarge {t : Tree} (h : t.Built) (g : 31 ≤ t.mass) :
    ∃ a b, t = merge a b ∧ a.Built ∧ b.Built ∧ Adj a.root b.root ∧
      a.mass = 16 ∧ 15 ≤ b.mass ∧ b.mass ≤ 16 ∧ a.degree = 4 ∧ b.degree = 4 := by
  have e := bigDegree h g
  cases t with
  | seed => simp [degree,kids] at e
  | merge a b =>
    obtain ⟨ha,hb⟩ := merge_built h
    have d := pairDegree h (show b ∈ (merge a b).kids by simp [kids])
    have m : (merge a b).mass = b.mass + a.mass := by simp [mass,cells]
    have w := h.1.2.2.2
    have p : a.degree = 4 := by simpa [degree,kids] using e
    have n := low_degree ha.1 (n:=4) (by omega)
    have v : 4 ≤ b.degree := by
      apply Nat.le_of_not_gt;intro ex
      have := low_degree hb.1 (n:=3) (by omega)
      omega
    exact ⟨a,b,rfl,ha,hb,h.1.2.2.1,by omega,by omega,by omega,p,by omega⟩

theorem halfChildren {t : Tree} (h : t.Built) (g : 15 ≤ t.mass) (d : t.degree = 4) :
    ∃ a b c f, t.kids = [a,b,c,f] ∧ (a.mass = 7 ∨ a.mass = 8) ∧
      b.mass = 4 ∧ c.mass = 2 ∧ f.mass = 1 := by
  have aux {l : List Tree} (e : l.length = 4) : ∃ a b c f, l = [a,b,c,f] := by
    obtain ⟨a,b,c,f,z,w,e⟩ := sixList (l:=seed (0,0)::seed (0,0)::l) (by simp [e])
    simp only [List.cons.injEq] at e
    exact ⟨c,f,z,w,e.2.2⟩
  obtain ⟨a,b,c,f,e⟩ := aux d
  have w := total t
  have u := serial h.1
  simp only [e,Ordered,wt,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at w u
  exact ⟨_,_,_,_,e,by omega,by omega,by omega,by omega⟩

end Hex.Tree
