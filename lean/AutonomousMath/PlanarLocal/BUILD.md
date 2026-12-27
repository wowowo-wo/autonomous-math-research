# Local build report

Checked on Windows with Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6)
and mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The following extract lists the generated modules in build order and the
axiom report for each submitted proof. Linter and deprecation warnings are
omitted. All modules compiled and only standard axioms appear.

```text
Definitions.Def_TCS500_A_Foundations
Definitions.Def_TCS500_A_Automata
Definitions.Def_TCS500_A_Network
Definitions.Def_TCS500_D_Foundations
Definitions.Def_TCS500_D_Graphs
Definitions.Def_ryo4376Layouts
Theorems.Thm_ryo4376_Reduction
'ryo4376.Reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
Definitions.Def_ryo4376Rounds
Theorems.Thm_ryo4376_PrivateLoss
'ryo4376.PrivateLoss' depends on axioms: [propext, Classical.choice, Quot.sound]
Theorems.Thm_ryo4376_Sixth
'ryo4376.Sixth' depends on axioms: [propext, Classical.choice, Quot.sound]
Theorems.Thm_ryo4376_PublicRound
'ryo4376.PublicRound' depends on axioms: [propext, Classical.choice, Quot.sound]
Theorems.Thm_ryo4376_Prediction
'ryo4376.Prediction' depends on axioms: [propext, Classical.choice, Quot.sound]
Solutions.Planar
'_private.Solutions.Planar.0.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
