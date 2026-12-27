import R009Board
set_option maxHeartbeats 4000000
namespace Hex
open Tree
def f5_5 : List Tree := [
  (merge (merge (merge (merge (merge (seed (2,2)) (seed (2,3))) (merge (seed (3,1)) (seed (4,0)))) (merge (merge (merge (seed (1,3)) (seed (0,3))) (seed (0,4))) (seed (1,4)))) (merge (merge (merge (seed (3,2)) (seed (4,1))) (merge (seed (4,2)) (seed (4,3)))) (merge (merge (seed (3,3)) (seed (2,4))) (merge (seed (3,4)) (seed (4,4)))))) (merge (merge (merge (merge (seed (2,1)) (seed (2,0))) (seed (3,0))) (merge (seed (1,2)) (seed (0,2)))) (merge (merge (seed (1,1)) (seed (0,1))) (merge (seed (1,0)) (seed (0,0))))))]

theorem base5_5 : Attain 5 5 1 :=
  byForest f5_5 (by decide +kernel)
def f5_7 : List Tree := [
  (merge (merge (merge (merge (merge (seed (2,2)) (seed (2,3))) (merge (seed (3,2)) (seed (3,3)))) (merge (merge (seed (1,3)) (seed (0,3))) (merge (seed (1,4)) (seed (0,4))))) (merge (merge (merge (seed (3,1)) (seed (3,0))) (seed (4,0))) (merge (seed (4,1)) (seed (5,0))))) (merge (merge (merge (seed (2,1)) (seed (2,0))) (merge (seed (1,2)) (seed (0,2)))) (merge (merge (seed (1,1)) (seed (1,0))) (merge (seed (0,1)) (seed (0,0)))))),
  (merge (merge (merge (merge (seed (5,3)) (seed (4,3))) (merge (seed (6,3)) (seed (6,4)))) (merge (merge (seed (4,4)) (seed (5,4))) (merge (seed (3,4)) (seed (2,4))))) (merge (merge (merge (seed (5,2)) (seed (6,2))) (merge (seed (4,2)) (seed (5,1)))) (merge (seed (6,1)) (seed (6,0)))))]

theorem base5_7 : Attain 5 7 2 :=
  byForest f5_7 (by decide +kernel)
def f5_8 : List Tree := [
  (merge (merge (merge (merge (merge (seed (1,2)) (seed (0,2))) (merge (seed (0,3)) (seed (0,4)))) (merge (seed (2,1)) (seed (3,0)))) (merge (merge (merge (seed (1,1)) (seed (0,1))) (seed (2,0))) (merge (seed (1,0)) (seed (0,0))))) (merge (merge (merge (seed (2,2)) (seed (3,1))) (merge (seed (1,3)) (seed (1,4)))) (merge (merge (seed (3,2)) (seed (2,3))) (merge (seed (3,3)) (seed (2,4)))))),
  (merge (merge (merge (merge (merge (seed (5,2)) (seed (4,2))) (merge (seed (4,3)) (seed (3,4)))) (merge (merge (seed (5,3)) (seed (4,4))) (seed (5,4)))) (merge (merge (merge (seed (5,1)) (seed (5,0))) (merge (seed (4,1)) (seed (4,0)))) (merge (seed (6,0)) (seed (6,1))))) (merge (merge (merge (seed (6,2)) (seed (7,2))) (merge (seed (7,1)) (seed (7,0)))) (merge (merge (seed (6,3)) (seed (6,4))) (merge (seed (7,3)) (seed (7,4))))))]

theorem base5_8 : Attain 5 8 2 :=
  byForest f5_8 (by decide +kernel)
def f5_9 : List Tree := [
  (merge (merge (merge (merge (merge (seed (1,2)) (seed (2,2))) (merge (seed (0,3)) (seed (0,2)))) (merge (merge (seed (2,1)) (seed (3,1))) (merge (seed (3,0)) (seed (4,0))))) (merge (merge (merge (seed (1,1)) (seed (1,0))) (seed (2,0))) (merge (seed (0,1)) (seed (0,0))))) (merge (merge (merge (seed (1,3)) (seed (0,4))) (merge (seed (1,4)) (seed (2,4)))) (merge (seed (2,3)) (seed (3,2))))),
  (merge (merge (merge (merge (merge (seed (6,2)) (seed (5,3))) (merge (seed (7,2)) (seed (8,2)))) (merge (merge (seed (7,1)) (seed (7,0))) (merge (seed (8,1)) (seed (8,0))))) (merge (merge (merge (seed (6,3)) (seed (6,4))) (merge (seed (5,4)) (seed (4,4)))) (merge (merge (seed (7,3)) (seed (7,4))) (merge (seed (8,3)) (seed (8,4)))))) (merge (merge (merge (merge (seed (5,2)) (seed (6,1))) (merge (seed (4,2)) (seed (4,1)))) (merge (merge (seed (4,3)) (seed (3,3))) (seed (3,4)))) (merge (merge (seed (5,1)) (seed (5,0))) (seed (6,0)))))]

theorem base5_9 : Attain 5 9 2 :=
  byForest f5_9 (by decide +kernel)
def f5_10 : List Tree := [
  (merge (merge (merge (merge (merge (seed (1,2)) (seed (0,2))) (merge (seed (0,3)) (seed (0,4)))) (merge (seed (1,3)) (seed (1,4)))) (merge (merge (merge (seed (1,1)) (seed (0,1))) (merge (seed (1,0)) (seed (0,0)))) (merge (seed (2,0)) (seed (3,0))))) (merge (merge (merge (merge (seed (2,2)) (seed (2,1))) (seed (3,2))) (merge (seed (3,1)) (seed (4,0)))) (merge (merge (seed (2,3)) (seed (2,4))) (merge (seed (3,3)) (seed (3,4)))))),
  (merge (merge (merge (merge (merge (seed (7,2)) (seed (6,3))) (merge (seed (8,1)) (seed (8,0)))) (merge (merge (seed (7,3)) (seed (7,4))) (merge (seed (6,4)) (seed (5,4))))) (merge (merge (merge (seed (8,2)) (seed (9,2))) (merge (seed (9,1)) (seed (9,0)))) (merge (merge (seed (8,3)) (seed (8,4))) (merge (seed (9,3)) (seed (9,4)))))) (merge (merge (merge (merge (seed (6,2)) (seed (7,1))) (merge (seed (5,3)) (seed (4,4)))) (merge (merge (seed (6,1)) (seed (6,0))) (seed (7,0)))) (merge (merge (merge (seed (5,2)) (seed (4,3))) (merge (seed (4,2)) (seed (4,1)))) (merge (seed (5,1)) (seed (5,0))))))]

theorem base5_10 : Attain 5 10 2 :=
  byForest f5_10 (by decide +kernel)
def f5_11 : List Tree := [
  (merge (merge (merge (merge (merge (seed (2,2)) (seed (3,1))) (merge (seed (1,2)) (seed (0,3)))) (merge (merge (seed (1,3)) (seed (0,4))) (merge (seed (1,4)) (seed (2,4))))) (merge (merge (merge (seed (2,1)) (seed (3,0))) (merge (seed (2,0)) (seed (1,0)))) (merge (merge (seed (1,1)) (seed (0,2))) (merge (seed (0,1)) (seed (0,0)))))) (merge (merge (merge (merge (seed (3,2)) (seed (2,3))) (merge (seed (4,2)) (seed (5,1)))) (merge (merge (seed (4,1)) (seed (4,0))) (seed (5,0)))) (merge (merge (seed (3,3)) (seed (4,3))) (merge (seed (3,4)) (seed (4,4)))))),
  (merge (merge (merge (merge (merge (seed (8,2)) (seed (9,1))) (merge (seed (9,2)) (seed (10,1)))) (merge (merge (seed (8,1)) (seed (8,0))) (merge (seed (9,0)) (seed (10,0))))) (merge (merge (merge (seed (8,3)) (seed (7,4))) (merge (seed (8,4)) (seed (9,4)))) (merge (merge (seed (9,3)) (seed (10,2))) (merge (seed (10,3)) (seed (10,4)))))) (merge (merge (merge (merge (seed (7,2)) (seed (6,3))) (merge (seed (7,3)) (seed (6,4)))) (merge (merge (seed (6,2)) (seed (5,2))) (merge (seed (5,3)) (seed (5,4))))) (merge (merge (seed (7,1)) (seed (6,1))) (merge (seed (7,0)) (seed (6,0))))))]

theorem base5_11 : Attain 5 11 2 :=
  byForest f5_11 (by decide +kernel)
def f5_12 : List Tree := [
  (merge (merge (merge (merge (merge (seed (2,2)) (seed (3,1))) (merge (seed (1,3)) (seed (1,4)))) (merge (merge (seed (2,1)) (seed (2,0))) (merge (seed (3,0)) (seed (4,0))))) (merge (merge (merge (seed (1,2)) (seed (0,2))) (merge (seed (0,3)) (seed (0,4)))) (merge (merge (seed (1,1)) (seed (0,1))) (merge (seed (1,0)) (seed (0,0)))))) (merge (merge (merge (merge (seed (3,2)) (seed (2,3))) (merge (seed (4,1)) (seed (5,0)))) (merge (merge (seed (3,3)) (seed (2,4))) (merge (seed (3,4)) (seed (4,4))))) (merge (merge (merge (seed (4,2)) (seed (4,3))) (merge (seed (5,2)) (seed (5,3)))) (merge (merge (seed (5,1)) (seed (6,0))) (merge (seed (6,1)) (seed (7,0))))))),
  (merge (merge (merge (merge (merge (seed (9,2)) (seed (10,2))) (merge (seed (9,1)) (seed (9,0)))) (merge (merge (merge (seed (10,1)) (seed (10,0))) (seed (11,0))) (seed (11,1)))) (merge (merge (merge (seed (9,3)) (seed (8,4))) (merge (seed (9,4)) (seed (10,4)))) (merge (merge (seed (10,3)) (seed (11,2))) (merge (seed (11,3)) (seed (11,4)))))) (merge (merge (merge (merge (seed (8,2)) (seed (8,3))) (merge (seed (7,2)) (seed (6,2)))) (merge (merge (seed (8,1)) (seed (7,1))) (seed (8,0)))) (merge (merge (merge (seed (7,3)) (seed (6,3))) (seed (7,4))) (merge (seed (6,4)) (seed (5,4))))))]

theorem base5_12 : Attain 5 12 2 :=
  byForest f5_12 (by decide +kernel)
def f5_18 : List Tree := [
  (merge (merge (merge (merge (merge (seed (2,2)) (seed (2,3))) (merge (seed (1,2)) (seed (0,2)))) (merge (merge (seed (1,3)) (seed (0,3))) (merge (seed (0,4)) (seed (1,4))))) (merge (merge (merge (seed (2,1)) (seed (2,0))) (merge (seed (3,0)) (seed (4,0)))) (merge (merge (seed (1,1)) (seed (0,1))) (merge (seed (1,0)) (seed (0,0)))))) (merge (merge (merge (merge (seed (3,2)) (seed (3,1))) (merge (seed (4,1)) (seed (5,0)))) (merge (merge (seed (4,2)) (seed (5,1))) (seed (5,2)))) (merge (merge (merge (seed (3,3)) (seed (2,4))) (seed (3,4))) (merge (merge (seed (4,3)) (seed (4,4))) (seed (5,3)))))),
  (merge (merge (merge (merge (merge (seed (9,2)) (seed (9,3))) (merge (seed (8,3)) (seed (8,4)))) (merge (merge (seed (10,1)) (seed (10,0))) (merge (seed (11,0)) (seed (12,0))))) (merge (merge (merge (seed (10,2)) (seed (11,1))) (merge (seed (11,2)) (seed (11,3)))) (merge (merge (seed (10,3)) (seed (9,4))) (merge (seed (10,4)) (seed (11,4)))))) (merge (merge (merge (merge (seed (8,2)) (seed (9,1))) (merge (seed (8,1)) (seed (9,0)))) (merge (merge (seed (7,3)) (seed (7,4))) (merge (seed (6,4)) (seed (5,4))))) (merge (merge (merge (seed (7,2)) (seed (6,3))) (merge (seed (6,2)) (seed (6,1)))) (merge (merge (seed (7,1)) (seed (8,0))) (merge (seed (7,0)) (seed (6,0))))))),
  (merge (merge (merge (merge (merge (seed (15,2)) (seed (15,1))) (merge (seed (16,2)) (seed (17,1)))) (merge (merge (seed (16,1)) (seed (17,0))) (merge (seed (16,0)) (seed (15,0))))) (merge (merge (merge (seed (15,3)) (seed (14,4))) (merge (seed (15,4)) (seed (16,4)))) (merge (merge (seed (16,3)) (seed (17,2))) (merge (seed (17,3)) (seed (17,4)))))) (merge (merge (merge (merge (seed (14,2)) (seed (14,3))) (merge (seed (14,1)) (seed (14,0)))) (merge (merge (seed (13,3)) (seed (12,4))) (seed (13,4)))) (merge (merge (merge (seed (13,2)) (seed (12,2))) (seed (12,3))) (merge (merge (seed (13,1)) (seed (12,1))) (seed (13,0))))))]

theorem base5_18 : Attain 5 18 3 :=
  byForest f5_18 (by decide +kernel)
def f9_16 : List Tree := [
  (merge (merge (merge (merge (merge (seed (8,1)) (seed (9,0))) (merge (seed (7,2)) (seed (6,3)))) (merge (merge (seed (9,1)) (seed (10,0))) (merge (seed (10,1)) (seed (11,0))))) (merge (merge (merge (merge (seed (7,1)) (seed (6,2))) (seed (7,0))) (seed (8,0))) (merge (merge (merge (seed (6,1)) (seed (5,1))) (seed (5,2))) (seed (6,0))))) (merge (merge (merge (seed (8,2)) (seed (7,3))) (merge (seed (8,3)) (seed (8,4)))) (merge (merge (seed (9,2)) (seed (9,3))) (merge (seed (10,2)) (seed (11,1)))))),
  (merge (merge (merge (merge (merge (seed (2,2)) (seed (1,2))) (merge (seed (3,2)) (seed (4,2)))) (merge (merge (seed (3,1)) (seed (4,0))) (merge (seed (4,1)) (seed (5,0))))) (merge (merge (merge (seed (2,1)) (seed (3,0))) (merge (seed (2,0)) (seed (1,0)))) (merge (merge (seed (1,1)) (seed (0,2))) (merge (seed (0,1)) (seed (0,0)))))) (merge (merge (merge (merge (seed (2,3)) (seed (1,3))) (merge (seed (3,3)) (seed (4,3)))) (merge (merge (seed (2,4)) (seed (2,5))) (merge (seed (3,4)) (seed (4,4))))) (merge (merge (merge (seed (1,4)) (seed (0,5))) (merge (seed (0,4)) (seed (0,3)))) (merge (merge (seed (1,5)) (seed (1,6))) (merge (seed (0,6)) (seed (0,7))))))),
  (merge (merge (merge (merge (merge (seed (12,3)) (seed (12,4))) (merge (seed (13,3)) (seed (13,4)))) (merge (merge (seed (11,3)) (seed (11,2))) (merge (seed (10,3)) (seed (9,4))))) (merge (merge (merge (seed (11,4)) (seed (10,4))) (merge (seed (11,5)) (seed (10,6)))) (merge (merge (seed (10,5)) (seed (9,5))) (merge (seed (9,6)) (seed (8,7)))))) (merge (merge (merge (merge (seed (13,2)) (seed (12,2))) (merge (seed (14,1)) (seed (14,0)))) (merge (merge (seed (13,1)) (seed (12,1))) (merge (seed (13,0)) (seed (12,0))))) (merge (merge (merge (seed (14,2)) (seed (15,2))) (merge (seed (15,1)) (seed (15,0)))) (merge (merge (seed (14,3)) (seed (15,3))) (merge (seed (14,4)) (seed (15,4))))))),
  (merge (merge (merge (merge (merge (seed (5,6)) (seed (4,7))) (merge (seed (6,5)) (seed (7,4)))) (merge (merge (seed (5,7)) (seed (4,8))) (merge (seed (5,8)) (seed (6,8))))) (merge (merge (merge (seed (6,6)) (seed (6,7))) (merge (seed (7,5)) (seed (8,5)))) (merge (merge (seed (7,6)) (seed (8,6))) (merge (seed (7,7)) (seed (7,8)))))) (merge (merge (merge (merge (seed (4,6)) (seed (3,6))) (merge (seed (4,5)) (seed (3,5)))) (merge (merge (seed (5,5)) (seed (6,4))) (merge (seed (5,4)) (seed (5,3))))) (merge (merge (merge (seed (3,7)) (seed (3,8))) (merge (seed (2,8)) (seed (1,8)))) (merge (merge (seed (2,7)) (seed (2,6))) (merge (seed (1,7)) (seed (0,8))))))),
  (merge (merge (merge (merge (merge (seed (12,7)) (seed (12,6))) (merge (seed (12,8)) (seed (11,8)))) (merge (merge (seed (13,6)) (seed (13,5))) (merge (seed (14,5)) (seed (15,5))))) (merge (merge (merge (seed (11,7)) (seed (10,8))) (merge (seed (11,6)) (seed (12,5)))) (merge (merge (seed (10,7)) (seed (9,7))) (merge (seed (9,8)) (seed (8,8)))))) (merge (merge (merge (seed (13,7)) (seed (13,8))) (merge (seed (14,6)) (seed (15,6)))) (merge (merge (seed (14,7)) (seed (15,7))) (merge (seed (14,8)) (seed (15,8))))))]

theorem base9_16 : Attain 9 16 5 :=
  byForest f9_16 (by decide +kernel)

end Hex
