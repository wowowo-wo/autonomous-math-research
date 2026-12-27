import R007Patrol
namespace Hidden
open Classical
variable {V : Type} (G : Arena V)

def positions := G.vs.flatMap fun c => G.vs.map fun r => (c,r)
theorem listed (c r : V) : (c,r) ∈ positions G :=
 List.mem_flatMap.mpr ⟨c,G.every c,List.mem_map.mpr ⟨r,G.every r,rfl⟩⟩
theorem size : (positions G).length = G.vs.length * G.vs.length := by
 have aux : ∀ l : List V, (l.flatMap fun c => G.vs.map fun r => (c,r)).length =
      l.length * G.vs.length := by
   intro l;induction l with
   | nil => simp
   | cons x l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
 exact aux _

noncomputable def remaining (k : Nat) (l : List (V × V)) :=
 (l.filter fun e => decide (¬Win G k e.1 e.2)).length

theorem down (k : Nat) (l : List (V × V)) :
    remaining G (k+1) l ≤ remaining G k l ∧
    (remaining G (k+1) l = remaining G k l →
     ∀ e ∈ l, Win G (k+1) e.1 e.2 → Win G k e.1 e.2) := by
 induction l with
 | nil => simp [remaining]
 | cons e l ih =>
   have mono : Win G k e.1 e.2 → Win G (k+1) e.1 e.2 := winMono G (Nat.le_succ _)
   have form : ∀ i, remaining G i (e::l) =
       if Win G i e.1 e.2 then remaining G i l else remaining G i l+1 := by
     intro i;unfold remaining
     by_cases h : Win G i e.1 e.2 <;> simp [h]
   rw [form,form]
   obtain ⟨h1,h2⟩ := ih
   constructor
   · split <;> split <;> first | omega | (exfalso;apply ‹¬Win G (k+1) _ _›;apply mono;assumption)
   · intro eq x hx
     rcases List.mem_cons.mp hx with he|he
     · subst x
       intro w
       rw [ite_eq_left w] at eq
       split at eq <;> first | assumption | omega
     · apply h2 _ x he
       split at eq <;> split at eq <;> first | omega | (exfalso;apply ‹¬Win G (k+1) _ _›;apply mono;assumption)

def Stable (k : Nat) := ∀ c r, Win G (k+1) c r → Win G k c r
theorem stable : ∃ k ≤ (positions G).length, Stable G k := by
 apply Classical.byContradiction
 intro h
 have aux : ∀ k ≤ (positions G).length+1, remaining G k (positions G) + k ≤ (positions G).length := by
   intro k;induction k with
   | zero =>
     intro _
     exact List.length_filter_le _ _
   | succ k ih =>
     intro hk
     have hprev := ih (by omega)
     obtain ⟨h1,h2⟩ := down G k (positions G)
     have hne : remaining G (k+1) (positions G) ≠ remaining G k (positions G) :=
       fun he => h ⟨k,by omega,fun c r => h2 he (c,r) (listed G c r)⟩
     omega
 have := aux _ (Nat.le_refl _); omega

theorem collapse {k : Nat} (s : Stable G k) (h : Nat) (c r : V) :
    Win G h c r → Win G k c r := by
 induction h generalizing c r with
 | zero => exact winMono G (Nat.zero_le _)
 | succ h ih =>
   intro w
   rw [Win] at w
   rcases w with prev|⟨y,a,now|later⟩
   · exact ih _ _ prev
   · exact s c r (Or.inr ⟨y,a,Or.inl now⟩)
   · exact s c r (Or.inr ⟨y,a,Or.inr (fun u b => ih _ _ (later _ b))⟩)

theorem finiteTest : Full G ↔ ∃ c, ∀ r, Win G (G.vs.length*G.vs.length) c r := by
 constructor
 · rintro ⟨c,all⟩
   obtain ⟨k,hk,s⟩ := stable G
   rw [size] at hk
   refine ⟨c,fun r => ?_⟩
   obtain ⟨h,hh⟩ := all r
   exact winMono G hk (collapse G s h c r hh)
 · rintro ⟨c,h⟩;exact ⟨c,fun r => ⟨_,h r⟩⟩
#print axioms finiteTest
end Hidden
