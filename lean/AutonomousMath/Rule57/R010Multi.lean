import R010Control
namespace Sweeps
variable {n : Nat} {hn : 4 ≤ n}
def multi (i : Fin n) (L : List (Fin n)) := gate i (fun s => L.all s)
theorem spare (L : List (Fin n)) (h : L.length < n) : ∃ d, d ∉ L := by
 apply Classical.byContradiction;intro he
 have le := (List.nodup_finRange n).length_le_of_subset
    (show List.finRange n ⊆ L from fun d _ => Classical.byContradiction fun hd => he ⟨d,hd⟩)
 rw [List.length_finRange] at le;omega

theorem all_same {L : List (Fin n)} {s t : Bits n} (h : ∀ i ∈ L, s i = t i) :
    L.all s = L.all t := by
 induction L with
 | nil => rfl
 | cons i L ih =>
   rw [List.all_cons,List.all_cons,h i (by simp),ih (fun u hu => h u (by simp [hu]))]

theorem dirty {i a b d : Fin n} {L : List (Fin n)}
    (di : d ≠ i) (da : d ≠ a) (db : d ≠ b) (ia : i ≠ a) (ib : i ≠ b)
    (dl : d ∉ L) (il : i ∉ L)
    (x : Builds hn (ccnot d a b)) (y : Builds hn (multi i (d::L))) :
    Builds hn (multi i (a::b::L)) := by
 apply (((x.thenDo y).thenDo x).thenDo y).eq
 funext s j
 let s1 := ccnot d a b s
 let s2 := multi i (d::L) s1
 let s3 := ccnot d a b s2
 change multi i (a::b::L) s j = multi i (d::L) s3 j
 have h1 : L.all s1 = L.all s := all_same (by
    intro z hz;have ne : z ≠ d := by intro e;subst z;contradiction
    simp [s1,gate,ne])
 have h2 : L.all s2 = L.all s1 := all_same (by
    intro z hz;have ne : z ≠ i := by intro e;subst z;contradiction
    simp [s2,multi,gate,ne])
 have h3 : L.all s3 = L.all s2 := all_same (by
    intro z hz;have ne : z ≠ d := by intro e;subst z;contradiction
    simp [s3,gate,ne])
 have hd : s3 d = s d := by
    simp [s3,s2,s1,multi,gate,di,Ne.symm ia,Ne.symm ib,Ne.symm da,Ne.symm db]
 by_cases ji : j=i
 · subst j
   have hi : s3 i = xor (s i) ((xor (s d) (s a && s b)) && L.all s) := by
     simp [s3,s2,multi,gate,Ne.symm di,h1]
     simp [s1,gate,Ne.symm di]
   simp [multi,gate,h3,h2,h1,hd,hi]
   cases s a <;> cases s b <;> cases s d <;> cases L.all s <;> simp
 by_cases jd : j=d
 · subst j;simp [multi,gate,hd,di]
 simp [s3,s2,s1,multi,gate,ji,jd]

theorem buildMulti (hn : 4 ≤ n) (i : Fin n) (L : List (Fin n))
    (nd : L.Nodup) (hi : i ∉ L) (space : L.length + 2 ≤ n) :
    Builds hn (multi i L) := by
 match L with
 | [] => exact buildInv hn _
 | [a] =>
   have h : i ≠ a := by simpa using hi
   apply (buildCnot hn i a h).eq
   simp [multi]
 | [a,b] =>
   simp at hi nd
   apply (buildCC hn i a b hi.1 hi.2 nd).eq
   simp [multi]
 | a::b::c::l =>
   obtain ⟨d,hd⟩ := spare (i::a::b::c::l) (by simp at space ⊢;omega)
   simp only [List.mem_cons,not_or] at hd hi
   simp only [List.nodup_cons,List.mem_cons,not_or] at nd
   exact dirty hd.1 hd.2.1 hd.2.2.1 hi.1 hi.2.1 (by simp [hd]) (by simp [hi])
     (buildCC hn d a b hd.2.1 hd.2.2.1 nd.1.1)
     (buildMulti hn i (d::c::l) (by simp [hd,nd]) (by simp [Ne.symm hd.1,hi])
       (by simp at space ⊢;omega))
termination_by L.length
end Sweeps
