import R010Schedule
namespace Sweeps
variable {k n : Nat}
def Classify (k : Nat) (f : X (k+4) → X (k+4)) := EvenPerm f ∨ Pack (Index k) f

theorem Classify.cat {f g : X (k+4) → X (k+4)} (a : Classify k f) (b : Classify k g) :
    Classify k (fun s => g (f s)) :=
 (bank k).iffBuilt.mp (.cat ((bank k).iffBuilt.mpr a) ((bank k).iffBuilt.mpr b))

def Apart (G : Net) (l : List Nat) :=
 ∀ i ∈ l, G.L i ∉ l ∧ G.R i ∉ l

theorem serialLayer (G : Net) (s : State) (l : List Nat) (nd : l.Nodup) (indep : Apart G l) :
    layer G s l = l.foldl (step G) s := by
 induction l generalizing s with
 | nil => funext z;simp [layer]
 | cons i l ih =>
   obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
   have a : Apart G l := by
     intro j hj;have h := indep j (by simp [hj])
     simp at h;exact ⟨h.1.2,h.2.2⟩
   rw [List.foldl_cons,←ih _ nl a]
   funext z
   by_cases h : z=i
   · subst z;simp [layer,step,ni]
   by_cases hz : z ∈ l
   · have h' := indep z (by simp [hz])
     simp at h';simp [layer,step,hz,h,h'.1.1,h'.2.1]
   simp [layer,step,h,hz]

-- This is the only remaining one-layer obligation needed for necessity.
def TiedLayer (k : Nat) (h : 4 ≤ k+4) :=
 ∀ l : List Nat, l.Nodup → (∀ i ∈ l, i < k+4) → ¬Apart (ring (k+4) h) l →
 ∃ f : X (k+4) → X (k+4), Pack (Index k) f ∧
    ∀ s, trim (layer (ring (k+4) h) s l) = f (trim s)

theorem scheduleClass (h : 4 ≤ k+4) (assumed : TiedLayer k h) (L : Sweep)
    (legal : ∀ l ∈ L, l.Nodup ∧ ∀ i ∈ l, i < k+4) :
    ∃ f : X (k+4) → X (k+4), Classify k f ∧
      ∀ s, trim (L.foldl (layer (ring (k+4) h)) s) = f (trim s) := by
 induction L with
 | nil => exact ⟨id,Or.inl .identity,fun _ => rfl⟩
 | cons l L ih =>
   obtain ⟨nd,sub⟩ := legal l (by simp)
   obtain ⟨g,hg,eg⟩ := ih (fun u hu => legal u (by simp [hu]))
   have ex : ∃ f : X (k+4) → X (k+4), Classify k f ∧
      ∀ s, trim (layer (ring (k+4) h) s l) = f (trim s) := by
     by_cases a : Apart (ring (k+4) h) l
     · obtain ⟨f,hf,ef⟩ := listEven h l sub
       exact ⟨f,Or.inl hf,fun s => by rw [serialLayer _ _ _ nd a,ef]⟩
     obtain ⟨f,hf,ef⟩ := assumed l nd sub a
     exact ⟨f,Or.inr hf,ef⟩
   obtain ⟨f,hf,ef⟩ := ex
   exact ⟨_,hf.cat hg,fun s => by rw [List.foldl_cons,eg,ef]⟩

theorem subLayer {L : Sweep} (nd : L.flatten.Nodup) {l : List Nat} (m : l ∈ L) :
    l.Nodup := by
 induction L with
 | nil => contradiction
 | cons u L ih =>
   rw [List.flatten_cons] at nd
   obtain ⟨a,b,_⟩ := List.nodup_append.mp nd
   rcases List.mem_cons.mp m with rfl|mm
   · exact a
   exact ih b mm

theorem reduction (k : Nat) (h : 4 ≤ k+4) (assumed : TiedLayer k h)
    (f : X (k+4) → X (k+4)) : Achieves h f ↔ Classify k f := by
 constructor
 · rintro ⟨w,hw,ef⟩
   have sub : ∀ l ∈ w.flatten, l.Nodup ∧ ∀ i ∈ l, i < k+4 := by
     intro l e
     obtain ⟨u,hu,hl⟩ := List.mem_flatten.mp e
     have ok := hw u hu
     exact ⟨subLayer ok.1 hl,fun i hi =>
       List.mem_range.mp ((ok.2 i).mp (List.mem_flatten.mpr ⟨l,hl,hi⟩))⟩
   obtain ⟨g,hg,eg⟩ := scheduleClass h assumed _ sub
   have eq : f=g := by
     funext x
     let y : State := fun i => if e : i<k+4 then x ⟨i,e⟩ else false
     have yt : trim y=x := by funext i;simp [trim,y]
     have e := (ef y).symm.trans (eg y)
     rwa [yt] at e
   rw [eq];exact hg
 exact synthesize k h f
#print axioms reduction
end Sweeps
