import Order7Split
import Order7Run.M0065
import Order7Run.M0066
import Order7Run.M0132

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1506 : nodeE 7 [3, 1238, 542740, 251721224] [2, 968, 469480, 228165344] [3, 2, 3, 2, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1238, 542740, 251721224], [3, 1240, 543464, 248288992], [1, 3, 2, 3, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1505, trivial⟩

theorem t1509 : nodeE 7 [3, 1274, 566068, 263070296] [4, 1580, 656752, 285470576] [0, 3, 3, 2, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1274, 566068, 263070296], [4, 1580, 656752, 285470576], [2, 0, 3, 3, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1508, trivial⟩

theorem t1511 : nodeE 7 [3, 1274, 566068, 263070296] [3, 1274, 563116, 256817960] [1, 3, 3, 2, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1274, 566068, 263070296], [4, 1546, 637100, 276941608], [1, 1, 3, 3, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1510, trivial⟩

theorem t1515 : nodeE 8 [4, 1584, 667488, 298064256] [4, 1652, 703408, 308168720] [3, 2, 0, 4, 2, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([5, 1824, 725088, 311888256], [4, 1652, 703408, 308168720], [3, 3, 2, 0, 4, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1514, trivial⟩

theorem t1518 : nodeE 7 [4, 1618, 687140, 306593224] [4, 1652, 703408, 308168720] [3, 0, 4, 2, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1618, 687140, 306593224], [5, 1924, 777392, 328292368], [1, 3, 0, 4, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1517, trivial⟩

theorem t1521 : nodeE 7 [3, 1312, 593504, 277940608] [4, 1616, 680080, 296819648] [1, 1, 4, 2, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1312, 593504, 277940608], [4, 1616, 680080, 296819648], [2, 1, 1, 4, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1520, trivial⟩

theorem t1527 : nodeE 7 [5, 1926, 785340, 339591528] [4, 1728, 758280, 337909344] [4, 3, 0, 3, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2198, 859324, 359715176], [4, 1728, 758280, 337909344], [3, 4, 3, 0, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1526, trivial⟩

theorem t1530 : nodeE 7 [4, 1656, 715032, 322287984] [4, 1728, 758280, 337909344] [2, 4, 0, 3, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1928, 789016, 342411632], [4, 1728, 758280, 337909344], [3, 2, 4, 0, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1529, trivial⟩

theorem t1532 : nodeE 7 [5, 1962, 808668, 350940600] [4, 1728, 758280, 337909344] [3, 4, 0, 3, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1962, 808668, 350940600], [5, 2000, 832264, 358032992], [1, 3, 4, 0, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1531, trivial⟩

end SevenDeck.Order7.Run
