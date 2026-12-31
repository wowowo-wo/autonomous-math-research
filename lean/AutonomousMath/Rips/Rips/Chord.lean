import Rips.Routes

namespace Rips
namespace Lower
variable {X A : Type} [AddCommGroup A] {G : Graph X A} {g : ℕ} {u v : X} {c : A}

private def Added (u v : X) (c : A) : Graph X A :=
  fun x y a => (x = u ∧ y = v ∧ a = c) ∨ (x = v ∧ y = u ∧ a = -c)

private theorem split {x y : X} {n : ℕ} {a : A}
    (h : Route (insertPair G u v c) n x y a) :
    Route G n x y a ∨ ∃ i j b d e z w, Route G i x z b ∧ Added u v c z w d ∧
      Route (insertPair G u v c) j w y e ∧ n = i+j+1 ∧ a = b+d+e := by
  induction h with
  | nil => exact .inl (.nil _)
  | @cons x y z a b n step tail ih =>
    rcases step with old|new
    · rcases ih with h|⟨i,j,r,d,e,p,q,t,h,l,hn,hb⟩
      · exact .inl (.cons old h)
      exact .inr ⟨i+1,j,a+r,d,e,p,q,.cons old t,h,l,by omega,by rw [hb]; abel⟩
    exact .inr ⟨0,n,0,a,b,x,y,.nil _,new,tail,by omega,by simp⟩

private theorem endpoint (s : Sym G) (h : Safe G g) (f : Far G g u v)
    (p : X → A)
    {x y : X} (hx : x = u ∨ x = v) (hy : y = u ∨ y = v)
    {n : ℕ} {a : A} (r : Route G n x y a) (hn : n ≤ g) : a = p y - p x := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rw [sub_self]; exact h r hn
  · exact False.elim (not_lt_of_ge hn (f r))
  · exact False.elim (not_lt_of_ge hn (f (r.reverse s)))
  · rw [sub_self]; exact h r hn

private theorem chord_path (s : Sym G) (h : Safe G g) (f : Far G g u v)
    (p : X → A) (hu : p u = 0) (hv : p v = c)
    {x y : X} (hx : x = u ∨ x = v) (hy : y = u ∨ y = v)
    {n : ℕ} {a : A} (r : Route (insertPair G u v c) n x y a) (hn : n ≤ g) :
    a = p y - p x := by
  induction n using Nat.strong_induction_on generalizing x a with
  | ind n ih =>
    rcases split r with old|⟨i,j,b,d,e,z,w,t,new,l,hij,rfl⟩
    · exact endpoint s h f p hx hy old hn
    have hz : z = u ∨ z = v := new.imp And.left And.left
    have hw : w = u ∨ w = v := new.elim (fun h => .inr h.2.1) (fun h => .inl h.2.1)
    have hd : d = p w - p z := by
      rcases new with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [hu,hv]
    rw [endpoint s h f p hx hz t (by omega),hd,ih j (by omega) hw l (by omega)]
    abel

theorem add_safe (s : Sym G) (h : Safe G g) (f : Far G g u v) (c : A) :
    Safe (insertPair G u v c) g := by
  classical
  intro n x a r hn
  rcases split r with old|⟨i,j,b,d,e,z,w,t,new,l,hij,rfl⟩
  · exact h old hn
  have ne : v ≠ u := by
    rintro rfl
    have := f (.nil _)
    omega
  let p := fun x => if x = u then (0:A) else c
  have hz : z = u ∨ z = v := new.imp And.left And.left
  have step : insertPair G u v c z w d := .inr new
  have loop := Route.cons step (l.append (t.mono (fun _ _ _ a => Or.inl a)))
  have eq := chord_path s h f p (by simp [p]) (by simp [p,ne]) hz hz loop (by omega)
  rw [sub_self] at eq
  rw [← eq]
  abel
end Lower
end Rips
