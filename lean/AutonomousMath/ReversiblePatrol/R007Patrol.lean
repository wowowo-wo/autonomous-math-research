import R007Tree
namespace Hidden
variable {V : Type} (G : Arena V)
def Allowed : V → Word V → Prop
 | _, [] => True
 | x, (u,v)::w => x=u ∧ Step G u v ∧ Allowed v w

theorem avoidAll (bad : ¬Full G) (c : V) :
    ∃ R : Response G, ∀ w, Allowed G c w → Safe G R c [] w := by
 obtain ⟨r,hr⟩ := escapeAny G bad c
 refine ⟨response G r,?_⟩
 have aux : ∀ w x h, Outside G x ((response G r).atH h) →
        Allowed G x w → Safe G (response G r) x h w := by
   intro w
   induction w with
   | nil => intro x h hx _;exact hx 0
   | cons e w ih =>
     obtain ⟨u,v⟩ := e
     intro x h hx hw
     obtain ⟨rfl,s,p⟩ := hw
     exact ⟨hx 0,(dodge G hx s).1,ih _ _ (follows G hx s) p⟩
 exact fun w => aux w c [] hr

theorem dichotomy (mob : Mobile G) :
    (Full G ∧ ∃ o, ∃ D : Device G o, AlmostSure G D) ∨
    (¬Full G ∧ ∀ c, ∃ R : Response G, ∀ w, Allowed G c w → Safe G R c [] w) := by
 by_cases h : Full G
 · exact Or.inl ⟨h,(equivalence G mob).mp h⟩
 · exact Or.inr ⟨h,avoidAll G h⟩
#print axioms dichotomy
end Hidden
