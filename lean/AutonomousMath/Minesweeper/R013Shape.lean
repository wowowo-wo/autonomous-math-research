import R013Board
namespace Sevens
inductive Layout (u : Point) : Finset Point → Nat → Prop where
  | empty : Layout u ∅ 0
  | single (v : Point) (hne : u ≠ v) (hn : near v u) : Layout u (quad v) 1
  | addH {S : Finset Point} {k : Nat} (prev : Layout u S k) (v : Point)
      (hd : Disjoint S (quad v ∪ quad (v.1+1,v.2)))
      (safe : k%2 = 1 → ¬ near v u ∧ ¬ near (v.1+1,v.2) u) :
      Layout u (S ∪ (quad v ∪ quad (v.1+1,v.2))) (k+2)
  | addV {S : Finset Point} {k : Nat} (prev : Layout u S k) (v : Point)
      (hd : Disjoint S (quad v ∪ quad (v.1,v.2+1)))
      (safe : k%2 = 1 → ¬ near v u ∧ ¬ near (v.1,v.2+1) u) :
      Layout u (S ∪ (quad v ∪ quad (v.1,v.2+1))) (k+2)
end Sevens
