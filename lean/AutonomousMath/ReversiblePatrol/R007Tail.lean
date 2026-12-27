import R007Trial
namespace Hidden
open Classical
variable {V : Type}

def mass {α : Type} (f : α → Nat) (l : List α) := (l.map f).sum

theorem massBound {α : Type} {f : α → Nat} {l : List α} {c : Nat}
    (hf : ∀ w ∈ l, f w ≤ c) : mass f l ≤ l.length*c := by
 induction l with
 | nil => simp [mass]
 | cons w l ih =>
   have h := hf w (by simp)
   have r := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
   simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
   omega

theorem oneLost {α : Type} {f : α → Nat} {l : List α} {c : Nat}
    (hf : ∀ w ∈ l, f w ≤ c) (hz : ∃ w ∈ l, f w = 0) :
    mass f l ≤ (l.length-1)*c := by
 induction l with
 | nil => simp at hz
 | cons x l ih =>
   have r := fun y (hy : y ∈ l) => hf y (List.mem_cons_of_mem _ hy)
   obtain ⟨w,hw,e⟩ := hz
   rcases List.mem_cons.mp hw with h|h
   · subst w; simpa [mass,e] using (massBound r)
   · have t := ih r ⟨w,h,e⟩
     have b := hf x (by simp)
     have pos : l.length > 0 := List.length_pos_of_mem h
     have eq : l.length*c = (l.length-1)*c+c := by
       rw [←Nat.succ_mul,show (l.length-1).succ=l.length by omega]
     simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.add_sub_cancel] at *
     omega

variable (G : Arena V) {o : V}

-- Counts surviving leaves of a depth-k tree with uniformly chosen branches.
noncomputable def survive (R : Response G) (D : Device G o) : Nat → Word V → Nat
 | 0, _ => 1
 | k+1,h => mass (fun w => if Safe G R o h w then survive R D k (h++w) else 0) D.menu

def entryWord (D : Device G o) : Word V := [(D.start,o)]
noncomputable def live (R : Response G) (D : Device G o) (k : Nat) : Nat :=
 if Safe G R D.start [] (entryWord G D) then survive G R D k (entryWord G D) else 0

def AlmostSure (D : Device G o) :=
  ∀ R : Response G, ∀ b : Nat, ∃ K, ∀ k ≥ K, b * live G R D k ≤ D.menu.length^k

theorem tailBound {D : Device G o} (hit : Hits G D) (R : Response G) (k : Nat) :
    live G R D k ≤ (D.menu.length-1)^k := by
 have step : ∀ h, survive G R D k h ≤ (D.menu.length-1)^k := by
   induction k with
   | zero => simp [survive]
   | succ k ih =>
     intro h
     rw [survive,Nat.pow_succ,Nat.mul_comm]
     apply oneLost
     · intro w _; split
       · exact ih _
       · omega
     · obtain ⟨w,hw,fail⟩ := hit R h
       exact ⟨w,hw,ite_eq_right fail⟩
 unfold live;split
 · exact step _
 · omega

theorem bernoulli (a k : Nat) : (a+k)*a^k ≤ a*(a+1)^k := by
 induction k with
 | zero => simp
 | succ k ih =>
   have aux := Nat.mul_le_mul_right (a+1) ih
   rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc, Nat.mul_right_comm _ (a^k) a]
   have cmp : (a+(k+1))*a ≤ (a+k)*(a+1) := by
     rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,Nat.succ_mul];omega
   have hh := Nat.mul_le_mul_right (a^k) cmp
   rw [Nat.mul_right_comm (a+k) (a+1) (a^k)] at hh
   rw [Nat.mul_assoc a ((a+1)^k)] at aux
   exact Nat.le_trans hh aux

theorem guaranteed {D : Device G o} (hit : Hits G D) : AlmostSure G D := by
 intro R b
 let a := D.menu.length-1
 have h : D.menu.length = a+1 := (Nat.sub_add_cancel (List.length_pos_iff.mpr D.nonempty)).symm
 refine ⟨b*a+1,?_⟩
 intro k hk
 have lt := Nat.mul_le_mul_left b (tailBound G hit R k)
 change _ ≤ b*a^k at lt
 rw [h]
 by_cases ha : a=0
 · cases k with
   | zero => omega
   | succ k => simp [ha] at lt;omega
 have h1 := Nat.mul_le_mul_right (a^k) (show a*b ≤ a+k by rw [Nat.mul_comm];omega)
 rw [Nat.mul_assoc] at h1
 exact Nat.le_trans lt (Nat.le_of_mul_le_mul_left (Nat.le_trans h1 (bernoulli a k)) (by omega))
end Hidden
