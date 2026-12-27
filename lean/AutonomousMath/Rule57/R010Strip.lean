import R010Window
namespace Sweeps.Local
variable {k : Nat}

def focus (h : 4 < k) (m : X (k+4)) : X 8 := fun i => m ⟨i.val,by omega⟩
def low (h : 4 < k) (i : Index k) : Index 4 :=
 (i.1,fun j => i.2 ⟨j.val,by omega⟩)
def embed (i : Index k) (x : X 8) : X (k+4) := fun j =>
 if h : j.val < 8 then x ⟨j.val,h⟩ else i.2 ⟨j.val-4,by omega⟩

theorem unembed (h : 4 < k) (i : Index k) (x : X 8) : focus h (embed i x) = x := by
 funext j; simp [focus,embed]

theorem transferIndex (h : 4 < k) {i j : Index k} {x y : X 8}
    (e : embed i x = embed j y) (z : low h i = low h j) : i=j := by
 apply Prod.ext
 · exact congrArg (fun a : Index 4 => a.1) z
 funext t
 by_cases ht : t.val < 4
 · exact congrArg (fun a : Index 4 => a.2 ⟨t.val,ht⟩) z
 have u := congrFun e (⟨t.val+4,by omega⟩ : Fin (k+4))
 simp [embed,show ¬ t.val+4 < 8 by omega] at u
 exact u

theorem inside (h : 4 < k) (m : X (k+4)) (x : X 8) (i : Index k)
    (t : Fin (k+4)) (lo : 0<t.val) (hi : t.val<7) :
    fire m (embed i x) t = fire (focus h m) x ⟨t.val,by omega⟩ := by
 have a : t.val ≠ k+3 := by omega
 have b : t.val + 1 ≠ 8 := by omega
 simp [fire,embed,focus,before,after,prev,nextSite,show t.val ≠ 0 by omega,a,b,
    show t.val<8 by omega,show t.val-1<8 by omega,show t.val+1<8 by omega]

theorem liftCollision (h : 4 < k) (m : X (k+4)) (i : Index k) {x y : X 8}
    (e : fire (focus h m) x = fire (focus h m) y)
    (b : side (d:=4) (focus h m) x = side (d:=4) (focus h m) y) :
    fire m (embed i x) = fire m (embed i y) := by
 simp [side,focus] at b
 obtain ⟨e0,e7,e1,e6⟩ := b
 funext t
 by_cases lo : t.val=0
 · have et : t=⟨0,by omega⟩ := Fin.ext lo
   rw [et]
   simp [fire,embed,before,after,prev,nextSite,show ¬ k+3 < 8 by omega]
   rw [e0]
   cases hm : m 0 <;> simp [hm] at e1 ⊢
   rw [e1]
 by_cases high : t.val<7
 · rw [inside h _ _ _ _ (by omega) high,inside h _ _ _ _ (by omega) high,e]
 by_cases last : t.val=7
 · have et : t=⟨7,by omega⟩ := Fin.ext last
   rw [et]
   simp [fire,embed,before,after,prev,nextSite,show 8 ≠ k+4 by omega]
   rw [e7]
   cases hm : m ⟨7,by omega⟩ <;> simp [hm] at e6 ⊢
   rw [e6]
 have same : ∀ u : Fin (k+4), u.val ≥ 7 ∨ u.val=0 → embed i x u = embed i y u := by
   intro u hu
   unfold embed;split
   · have d : u.val=7 ∨ u.val=0 := by omega
     rcases d with a|a
     · rename_i hl;rw [show (⟨u.val,hl⟩ : Fin 8) = 7 from Fin.ext a];exact e7
     · rename_i hl;rw [show (⟨u.val,hl⟩ : Fin 8) = 0 from Fin.ext a];exact e0
   rfl
 unfold fire
 rw [same t (by omega),same (before t) (by unfold before prev;dsimp;split <;> omega),
    same (after t) (by unfold after nextSite;dsimp;split <;> omega)]

theorem fromBig (h : 4 < k) (m : X (k+4)) (x : m ⟨3,by omega⟩) (y : m ⟨4,by omega⟩) :
    Pack (Index k) (fire m) := by
 obtain ⟨a,inj,col⟩ := goodWindow (d:=4) (by decide) (focus h m) x y
 refine ⟨fun i b => embed i (a (low h i) b),?_,?_⟩
 · intro i b j c e
   have eq := congrArg (focus h) e
   simp only [unembed] at eq
   obtain ⟨hi,hb⟩ := inj eq
   exact ⟨transferIndex h e hi,hb⟩
 intro i
 exact liftCollision h m i (col _).1 (col _).2
end Sweeps.Local
