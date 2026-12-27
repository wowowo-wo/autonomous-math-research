import Theorems.Thm_ryo4376_Reduction
import Theorems.Thm_ryo4376_Prediction
import Definitions.Def_TCS500_D_Graphs
theorem solution : TCS500.Full.D.planarLocal :=
  ryo4376.Reduction ryo4376.Prediction
