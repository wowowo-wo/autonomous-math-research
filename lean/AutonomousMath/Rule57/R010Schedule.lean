import R010Tie
namespace Sweeps
variable {k n : Nat} {hn : 4 ≤ n}
theorem EvenPerm.injective {f : X n → X n} (h : EvenPerm f) : Inject f := by
 classical
 induction h with
 | identity => exact fun _ _ e => e
 | add _ a b c d _ _ ih =>
   intro x y e
   have eq := congrArg (fun s => exchange a b (exchange c d s)) e
   simp only [exchange_twice] at eq
   exact ih eq

def Bank.post {I : Type} {f : X n → X n} (B : Bank I f) {g : X n → X n} (hg : Inject g) :
    Bank I (fun s => g (f s)) where
 slot := B.slot
 inj := B.inj
 tie := fun i => congrArg g (B.tie i)
 exactPairs := fun _ _ e => B.exactPairs (hg e)
 hole := fun i => g (B.hole i)
 disjoint := fun _ _ e => B.disjoint (hg e)
 missing := fun i _ e => B.missing i _ (hg e)
 first := B.first
 second := B.second
 distinct := B.distinct

abbrev Sweep := List (List Nat)
abbrev Schedule := List Sweep

def layer (G : Net) (s : State) (l : List Nat) : State :=
 fun j => if j ∈ l then bit (s (G.L j)) (s j) (s (G.R j)) else s j
def Legal (hn : 4 ≤ n) (w : Sweep) := Full (ring n hn) w.flatten
def Eval (hn : 4 ≤ n) (W : Schedule) (s : State) :=
 W.flatten.foldl (layer (ring n hn)) s
def Achieves (hn : 4 ≤ n) (f : X n → X n) :=
 ∃ W : Schedule, (∀ w ∈ W, Legal hn w) ∧ ∀ s, trim (Eval hn W s) = f (trim s)
def serial (l : List Nat) : Sweep := l.map fun i => [i]
@[simp] theorem flatSerial (l : List Nat) : (serial l).flatten=l := by
 induction l with
 | nil => rfl
 | cons i l ih => simp [serial] at ih ⊢;exact ih
theorem serialRun (G : Net) (l : List Nat) (s : State) :
    (serial l).foldl (layer G) s = l.foldl (step G) s := by
 have h : ∀ s i, layer G s [i] = step G s i := by
   intro s i;funext j;simp [layer,step];grind
 induction l generalizing s with
 | nil => rfl
 | cons i l ih =>
   change (serial l).foldl _ (layer G s [i]) = _
   rw [h,ih];rfl

theorem strictOK (hn : 4 ≤ n) {f : X n → X n} (hf : EvenPerm f) : Achieves hn f := by
 obtain ⟨w,h,e⟩ := strictRealization hn hf
 refine ⟨w.map serial,?_,?_⟩
 · intro a ha; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
   unfold Legal;rw [flatSerial];exact h b hb
 · have eq : ∀ l : List (List Nat), ∀ s, Eval hn (l.map serial) s =
        l.flatten.foldl (step (ring n hn)) s := by
     intro l;induction l with
     | nil => exact fun s => rfl
     | cons a l ih =>
       intro s; unfold Eval at *
       simp only [List.map_cons,List.flatten_cons,List.foldl_append,serialRun,ih]
   intro s; rw [eq,e]

def rest (k : Nat) := (List.range (k+4)).filter fun j => j != 1 && j != 2
def mixed (k : Nat) : Sweep := [1,2] :: serial (rest k)
theorem mixedLegal (k : Nat) (h : 4 ≤ k+4) : Legal h (mixed k) := by
 unfold Legal mixed
 rw [List.flatten_cons,flatSerial]
 simp only [Full,ring,rest]
 refine ⟨List.nodup_append.mpr ⟨by decide,List.nodup_range.filter _,?_⟩,?_⟩
 · intro a ha b hb eq;subst b;simp at ha hb;grind
 · intro i;simp;grind

theorem tieStep (h : 4 ≤ k+4) (s : State) :
    trim (layer (ring (k+4) h) s [1,2]) = tieMap (trim s : X (k+4)) := by
 funext z
 unfold tieMap join quad tail layer trim
 by_cases a : z.val=1
 · simp [a,ring,prev,nextSite,tie4]
 by_cases b : z.val=2
 · simp [b,ring,prev,nextSite,tie4]
 by_cases c : z.val=0
 · simp [c,tie4]
 by_cases d : z.val=3
 · simp [d,tie4]
 simp [a,b,c,d];congr;omega

theorem oneTie (k : Nat) (hn : 4 ≤ k+4) :
    ∃ f : X (k+4) → X (k+4), Nonempty (Bank (Index k) f) ∧ Achieves hn f := by
 obtain ⟨g,hg,eq⟩ := listEven hn (rest k)
   (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1)
 refine ⟨_,⟨(bank k).post hg.injective⟩,[mixed k],?_,?_⟩
 · intro w hw;rw [List.mem_singleton.mp hw];exact mixedLegal _ _
 · intro s
   unfold Eval mixed
   simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.foldl_cons,serialRun,eq,tieStep]

theorem composeOK {f g : X n → X n} (a : Achieves hn f) (b : Achieves hn g) :
    Achieves hn (fun x => g (f x)) := by
 obtain ⟨x,hx,ex⟩ := a
 obtain ⟨y,hy,ey⟩ := b
 refine ⟨x++y,?_,?_⟩
 · intro w hw;rcases List.mem_append.mp hw with h|h
   · exact hx _ h
   exact hy _ h
 intro s
 unfold Eval at *
 rw [List.flatten_append,List.foldl_append,ey,ex]

theorem synthesize (k : Nat) (hn : 4 ≤ k+4) (f : X (k+4) → X (k+4))
    (h : EvenPerm f ∨ Pack (Index k) f) : Achieves hn f := by
 obtain ⟨t,⟨b⟩,a⟩ := oneTie k hn
 have gen := b.iffBuilt.mpr h
 clear h
 induction gen with
 | perm e => exact strictOK hn e
 | tie => exact a
 | cat _ _ x y => exact composeOK x y
#print axioms synthesize
end Sweeps
