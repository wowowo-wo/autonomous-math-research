import Recover.Hard
import Recover.Host

/-! # Sharpness for two prescribed budgets -/
namespace Recover
open Grid

/-- The finite family is fixed before choosing the protocol. It consists
of metrics of diameter one with at most six positive distances. Each
successful protocol has an input on which its expected cost is at least
one hundred-thousandth of the smaller of the two scales. -/
theorem lower_bound {n K S : ℕ} (hn : 256 ≤ n) (hk : 256*n ≤ K)
    (hs : K ≤ S) (cap : S ≤ n^2) : Hard n K S := by
  obtain ⟨h,f,p,m,dim⟩ := dimensions hn hk hs cap
  apply hard_family dim
  intro u
  refine ⟨_,?_,padded_realized m dim.choices u⟩
  rw [dim.padded_size]
  exact dim.edges

end Recover
