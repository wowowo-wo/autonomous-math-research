import R007Tail
namespace Hidden
open Classical
variable {V : Type} (G : Arena V)

def Outside (c r : V) := ∀ h, ¬Win G h c r

theorem dodge {c r y : V} (hr : Outside G c r) (hy : Step G c y) :
    ¬G.catchAt y r ∧ ∃ s, Step G r s ∧ Outside G y s := by
 constructor
 · exact fun h => hr 1 (Or.inr ⟨_,hy,Or.inl h⟩)
 · apply Classical.byContradiction
   intro hn
   have ex : ∀ x ∈ G.vs, ∃ h, Step G r x → Win G h y x := by
     intro x _
     by_cases a : Step G r x
     · have e : ∃ h, Win G h y x := by
         apply Classical.byContradiction
         intro hw;exact hn ⟨x,a,fun h w => hw ⟨h,w⟩⟩
       obtain ⟨h,hh⟩ := e
       exact ⟨h,fun _ => hh⟩
     · exact ⟨0,fun h => False.elim (a h)⟩
   obtain ⟨h,all⟩ := boundList (P := fun x k => Step G r x → Win G k y x)
      (fun _ _ _ le f z => winMono G le (f z)) G.vs ex
   exact hr (h+1) (Or.inr ⟨_,hy,Or.inr (fun s => all s (G.every s))⟩)

theorem policy (r : V) (e : V × V) : ∃ s, Step G r s ∧
   (Outside G e.1 r → Step G e.1 e.2 → Outside G e.2 s) := by
 by_cases h : Outside G e.1 r ∧ Step G e.1 e.2
 · obtain ⟨s,hs,hx⟩ := (dodge G h.1 h.2).2
   exact ⟨s,hs,fun _ _ => hx⟩
 · exact ⟨r,Or.inl rfl,fun a b => False.elim (h ⟨a,b⟩)⟩

noncomputable def response (r : V) : Response G where
 atH h := h.foldl (fun x e => (policy G x e).choose) r
 legal h e := by
   rw [List.foldl_append];exact (policy G _ e).choose_spec.1

theorem follows {r c y : V} {h : Word V}
    (ho : Outside G c ((response G r).atH h)) (hy : Step G c y) :
    Outside G y ((response G r).atH (h++[(c,y)])) := by
 unfold response;dsimp only; rw [List.foldl_append]
 exact (policy G _ (c,y)).choose_spec.2 ho hy

theorem escape {r c y : V} {h w : Word V}
    (ho : Outside G c ((response G r).atH h)) (path : Walk G c w y) :
    Safe G (response G r) c h w ∧ Outside G y ((response G r).atH (h++w)) := by
 induction w generalizing c h with
 | nil => change c=y at path;subst c;exact ⟨ho 0,by simpa⟩
 | cons e w ih =>
   obtain ⟨u,v⟩ := e
   obtain ⟨rfl,a,rest⟩ := path
   have s : Step G c v := Or.inr a
   obtain ⟨hs,he⟩ := ih (follows G ho s) rest
   exact ⟨⟨ho 0,(dodge G ho s).1,hs⟩,by simpa using he⟩

theorem escapeAny (bad : ¬Full G) (c : V) : ∃ r, Outside G c r := by
 apply Classical.byContradiction
 intro hn
 apply bad;refine ⟨c,?_⟩
 intro r
 apply Classical.byContradiction; intro he
 exact hn ⟨r,fun h w => he ⟨h,w⟩⟩

theorem massEqual {α : Type} {f : α → Nat} {l : List α} {c : Nat}
    (hf : ∀ w ∈ l, f w = c) : mass f l = l.length*c := by
 induction l with
 | nil => simp [mass]
 | cons w l ih =>
   have h := hf w (by simp)
   have r := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
   simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
   omega

theorem forever {o r : V} (D : Device G o) {h : Word V}
    (ho : Outside G o ((response G r).atH h)) (k : Nat) :
    survive G (response G r) D k h = D.menu.length^k := by
 induction k generalizing h with
 | zero => simp [survive]
 | succ k ih =>
   rw [survive,Nat.pow_succ,Nat.mul_comm]
   apply massEqual
   intro w hw
   obtain ⟨hs,he⟩ := escape G ho (D.legal w hw).valid.2.1
   rw [ite_eq_left hs];exact ih he

theorem failAny (bad : ¬Full G) {o : V} (D : Device G o) : ¬AlmostSure G D := by
 obtain ⟨r,hr⟩ := escapeAny G bad D.start
 have path : Walk G D.start (entryWord G D) o := ⟨rfl,D.entry,rfl⟩
 have initial : Outside G D.start ((response G r).atH []) := hr
 obtain ⟨hs,he⟩ := escape G initial path
 intro wins
 obtain ⟨k,hk⟩ := wins (response G r) 2
 have hl := hk k (Nat.le_refl k)
 unfold live at hl
 rw [ite_eq_left hs,←List.nil_append (entryWord G D),forever G D he] at hl
 have := Nat.pow_pos (n := k) (List.length_pos_iff.mpr D.nonempty)
 omega

theorem equivalence (mob : Mobile G) : Full G ↔ ∃ o, ∃ D : Device G o, AlmostSure G D := by
 constructor
 · intro h;obtain ⟨o,D,hit⟩ := device G mob h
   exact ⟨o,D,guaranteed G hit⟩
 · rintro ⟨o,D,h⟩;exact Classical.byContradiction fun bad => failAny G bad D h
#print axioms equivalence
end Hidden
