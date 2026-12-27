import R010Parity
namespace Sweeps
open Classical
variable {n : Nat} {hn : 4 ≤ n}
theorem evenIf (i j : Fin n) (ij : i ≠ j) (L : List (Fin n)) (P : Bits n → Prop)
    (a : ∀ x, P (invBit i x) ↔ P x) (b : ∀ x, P (invBit j x) ↔ P x)
    (fixed : ∀ x y, P x → P y → ∀ z, z ≠ i → z ≠ j → z ∉ L → x z = y z) :
    EvenPerm (actIf i P) := by
 induction L generalizing P with
 | nil => exact planeEven i j ij P a b (fun x y p q z h d => fixed x y p q z h d (by simp))
 | cons k L ih =>
   by_cases eq : k=i ∨ k=j
   · apply ih P a b
     intro x y p q z h d e
     exact fixed x y p q z h d (by simp;grind)
   have ki : k ≠ i := fun h => eq (.inl h)
   have kj : k ≠ j := fun h => eq (.inr h)
   let Q := fun (u : Bool) (s : Bits n) => P s ∧ s k = u
   have sub : ∀ u, EvenPerm (actIf i (Q u)) := by
     intro u
     apply ih
     · intro x; unfold Q;rw [a];simp [gate,ki]
     · intro x; unfold Q;rw [b];simp [gate,kj]
     intro x y hx hy z h d e
     by_cases zk : z=k
     · subst z;exact hx.2.trans hy.2.symm
     exact fixed x y hx.1 hy.1 z h d (by simp [zk,e])
   have eqf : actIf i P = fun x => actIf i (Q true) (actIf i (Q false) x) := by
     funext x
     have stable : invBit i x k = x k := by simp [gate,ki]
     by_cases h : P x <;> cases u : x k <;> simp [actIf,Q,u,h,stable]
   rw [eqf];exact (sub false).cat (sub true)

theorem gateEven (i j : Fin n) (ij : i ≠ j) (test : Bits n → Bool)
    (a : ∀ x, test (invBit i x) = test x) (b : ∀ x, test (invBit j x) = test x) :
    EvenPerm (gate i test) := by
 have e : gate i test = actIf i (fun s => test s) := by
   funext s z;cases h : test s <;> simp [actIf,gate,h]
 rw [e]
 exact evenIf i j ij (List.finRange n) _ (by intro x;rw [a]) (by intro x;rw [b])
    (fun _ _ _ _ z _ _ h => False.elim (h (List.mem_finRange z)))

theorem siteEven (hn : 4 ≤ n) (i : Nat) (hi : i < n) :
    ∃ f : Bits n → Bits n, EvenPerm f ∧ ∀ s, trim (step (ring n hn) s i) = f (trim s) := by
 let t : Fin n := ⟨i,hi⟩
 let l : Fin n := ⟨prev n i,prev_lt hi⟩
 let r : Fin n := ⟨nextSite n i,by unfold nextSite;grind⟩
 have lt : l ≠ t := by simp [l,t,Fin.ext_iff,prev];grind
 have rt : r ≠ t := by simp [r,t,Fin.ext_iff,nextSite];grind
 obtain ⟨j,hj⟩ := spare [t,l,r] (by simp;omega)
 simp at hj
 let test := fun s : Bits n => s l || !s r
 refine ⟨gate t test,gateEven t j (Ne.symm hj.1) test ?_ ?_,?_⟩
 · intro x;simp [test,gate,lt,rt]
 · intro x;simp [test,gate,Ne.symm hj.2.1,Ne.symm hj.2.2]
 intro s;funext z
 by_cases e : z=t
 · subst z;cases a : s (prev n i) <;> cases b : s (nextSite n i) <;> simp [trim,t,gate,step,bit,ring,test,l,r,a,b]
 have ht : z.val ≠ i := fun h => e (Fin.ext h)
 simp [trim,gate,step,e,ht]

theorem listEven (hn : 4 ≤ n) (l : List Nat) (h : ∀ i ∈ l, i < n) :
    ∃ f : Bits n → Bits n, EvenPerm f ∧ ∀ s, trim (l.foldl (step (ring n hn)) s) = f (trim s) := by
 induction l with
 | nil => exact ⟨id,.identity,fun _ => rfl⟩
 | cons i l ih =>
   obtain ⟨a,ha,ea⟩ := siteEven hn i (h i (by simp))
   obtain ⟨b,hb,eb⟩ := ih (fun j e => h j (by simp [e]))
   exact ⟨_,ha.cat hb,fun s => by rw [List.foldl_cons,eb,ea]⟩

theorem strictIff (hn : 4 ≤ n) (f : Bits n → Bits n) : EvenPerm f ↔
    ∃ W : List (List Nat), (∀ w ∈ W, Full (ring n hn) w) ∧
    ∀ s, trim (W.flatten.foldl (step (ring n hn)) s) = f (trim s) := by
 constructor
 · exact strictRealization hn
 rintro ⟨w,all,eq⟩
 have h : ∀ i ∈ w.flatten, i < n := by
   intro i hi;obtain ⟨v,hv,e⟩ := List.mem_flatten.mp hi
   exact List.mem_range.mp (((all v hv).2 i).mp e)
 obtain ⟨g,hg,eg⟩ := listEven hn _ h
 have same : f = g := by
   funext s
   let y : State := fun i => if h : i<n then s ⟨i,h⟩ else false
   have yt : trim y = s := by funext i;simp [trim,y]
   have hfg := (eq y).symm.trans (eg y)
   rwa [yt] at hfg
 rw [same];exact hg
#print axioms strictIff
end Sweeps
