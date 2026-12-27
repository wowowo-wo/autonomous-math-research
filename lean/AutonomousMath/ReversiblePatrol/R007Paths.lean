import R007Game
namespace Hidden
open Classical
variable {V : Type} (G : Arena V)

noncomputable def plans : Nat → V → List (Word V)
 | 0, _ => [[]]
 | k+1,c => G.vs.flatMap fun y =>
     if G.adj c y then (plans k y).map (fun w => (c,y)::w) else []

theorem addPlan {k : Nat} {c y : V} {w : Word V}
    (adj : G.adj c y) (h : w ∈ plans G k y) :
    (c,y)::w ∈ plans G (k+1) c := by
 rw [plans]
 exact List.mem_flatMap.mpr ⟨y,G.every y,by rw [ite_eq_left adj];exact List.mem_map.mpr ⟨w,h,rfl⟩⟩

theorem allPlans {k : Nat} {c : V} {w : Word V} (hw : w ∈ plans G k c) :
    w.length = k ∧ ∃ z, Walk G c w z := by
 induction k generalizing c w with
 | zero =>
   simp [plans] at hw;subst w;exact ⟨rfl,c,rfl⟩
 | succ k ih =>
   rw [plans] at hw
   obtain ⟨y,_,h⟩ := List.mem_flatMap.mp hw
   by_cases hy : G.adj c y
   · rw [ite_eq_left hy] at h
     obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
     obtain ⟨hl,z,hz⟩ := ih hv
     exact ⟨by simp [hl],z,rfl,hy,hz⟩
   · simp [hy] at h

theorem available (mob : Mobile G) (k : Nat) (c : V) : ∃ w, w ∈ plans G k c := by
 induction k generalizing c with
 | zero => exact ⟨[],by simp [plans]⟩
 | succ k ih =>
   obtain ⟨y,hy⟩ := mob c
   obtain ⟨w,hw⟩ := ih y
   exact ⟨_,addPlan G hy hw⟩

theorem advance {k : Nat} {c r : V} (hw : Win G (k+1) c r)
    (hn : ¬G.catchAt c r) : ∃ y, G.adj c y ∧
       (G.catchAt y r ∨ ∀ s, Step G r s → Win G k y s) := by
 induction k with
 | zero =>
   rw [Win] at hw
   rcases hw with h|⟨y,rfl|adj,h⟩
   · exact False.elim (hn h)
   · rcases h with h|h
     · exact False.elim (hn h)
     · exact False.elim (hn (h r (Or.inl rfl)))
   · exact ⟨_,adj,h⟩
 | succ k ih =>
   have prior : Win G (k+1) c r → ∃ y, G.adj c y ∧
       (G.catchAt y r ∨ ∀ s, Step G r s → Win G (k+1) y s) := by
     intro h
     obtain ⟨y,hy,hs⟩ := ih h
     exact ⟨y,hy,hs.imp_right (fun f s z => winMono G (Nat.le_succ _) (f s z))⟩
   rw [Win] at hw
   rcases hw with h|⟨y,rfl|adj,h⟩
   · exact prior h
   · rcases h with h|h
     · exact False.elim (hn h)
     · exact prior (h r (Or.inl rfl))
   · exact ⟨_,adj,h⟩

theorem strike (mob : Mobile G) (R : Response G) {c : V} {h : Word V}
    {k : Nat} (w : Win G k c (R.atH h)) : ∃ v ∈ plans G k c, ¬ Safe G R c h v := by
 induction k generalizing c h with
 | zero => exact ⟨[],by simp [plans],fun f => f w⟩
 | succ k ih =>
   by_cases caught : G.catchAt c (R.atH h)
   · obtain ⟨v,hv⟩ := available G mob (k+1) c
     refine ⟨_,hv,?_⟩
     cases v with
     | nil => exact fun f => f caught
     | cons _ _ => exact fun f => f.1 caught
   obtain ⟨y,adj,hits|reduces⟩ := advance G w caught
   · obtain ⟨v,hv⟩ := available G mob k y
     exact ⟨_,addPlan G adj hv,fun f => f.2.1 hits⟩
   · obtain ⟨v,hv,hs⟩ := ih (reduces _ (R.legal h (c,y)))
     exact ⟨_,addPlan G adj hv,fun f => hs f.2.2⟩
end Hidden
