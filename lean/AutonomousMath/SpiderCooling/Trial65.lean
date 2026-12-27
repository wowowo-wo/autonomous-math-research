import Budget65
namespace Cooling65.Packing

def trial65 (S : Spider) (h : Nat) := (books S h).any fun b =>
  (frames b).any fun F => (List.range (S.arms+1)).any fun r =>
    search F.L.track F.R.track b.e (r+1) (cap65 S h) (lengths65 b)

theorem trial_eq65 (S : Spider) (h : Nat) : trial65 S h=sweep65 S h := by
  apply Bool.eq_iff_iff.mpr
  simp only [trial65,sweep65,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨b,m,F,f,r,t,y⟩
    rw [search_eq (fuelBound65 b t)] at y
    exact ⟨b,m,F,f,r,t,y⟩
  rintro ⟨b,m,F,f,r,t,y⟩
  refine ⟨b,m,F,f,r,t,?_⟩
  rw [search_eq (fuelBound65 b t)]
  exact y

private def path65 (n : Nat) : Spider := ⟨1,fun _ => n+1,fun _ _ _ => by omega⟩
#guard !(trial65 (path65 0) 1)
#guard trial65 (path65 2) 1 == run (path65 2) 3
#print axioms trial_eq65
end Cooling65.Packing
