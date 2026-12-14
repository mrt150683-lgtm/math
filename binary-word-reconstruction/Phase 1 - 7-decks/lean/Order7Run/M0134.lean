import Order7Split
import Order7Run.M0063
import Order7Run.M0064
import Order7Run.M0065
import Order7Run.M0131

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1470 : nodeE 7 [4, 1506, 608940, 265503528] [2, 968, 469480, 228165344] [4, 3, 2, 2, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1506, 608940, 265503528], [3, 1240, 543464, 248288992], [1, 4, 3, 2, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1469, trivial⟩

theorem t1473 : nodeE 8 [3, 1236, 538632, 248199984] [3, 1274, 563116, 256817960] [2, 1, 4, 2, 2, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1476, 596232, 262023984], [3, 1274, 563116, 256817960], [3, 2, 1, 4, 2, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1472, trivial⟩

theorem t1477 : nodeE 8 [3, 1236, 538632, 248199984] [4, 1512, 617448, 268412640] [0, 2, 4, 2, 2, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1476, 596232, 262023984], [4, 1512, 617448, 268412640], [3, 0, 2, 4, 2, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1476, trivial⟩

theorem t1479 : nodeE 10 [3, 1236, 538632, 248199984] [3, 1240, 543464, 248288992] [2, 2, 1, 2, 4, 2, 2, 1, 1, 3] = true :=
  nodeE_split 10 (by decide) [([3, 1236, 538632, 248199984], [3, 1240, 543464, 248288992], [2, 2, 2, 1, 2, 4, 2, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1478, trivial⟩

theorem t1486 : nodeE 8 [4, 1510, 616724, 271844872] [3, 1310, 586444, 268167032] [3, 3, 1, 3, 2, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([5, 1750, 674324, 285668872], [3, 1310, 586444, 268167032], [3, 3, 3, 1, 3, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1485, trivial⟩

theorem t1488 : nodeE 8 [5, 1782, 690708, 291968520] [3, 1310, 586444, 268167032] [4, 3, 1, 3, 2, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([5, 1782, 690708, 291968520], [5, 1790, 701644, 295815032], [0, 4, 3, 1, 3, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1487, trivial⟩

theorem t1491 : nodeE 8 [4, 1544, 636376, 280373840] [3, 1310, 586444, 268167032] [2, 4, 1, 3, 2, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1544, 636376, 280373840], [4, 1550, 644044, 281991032], [1, 2, 4, 1, 3, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1490, trivial⟩

theorem t1495 : nodeE 7 [2, 932, 449104, 223068608] [3, 1274, 563116, 256817960] [1, 2, 3, 2, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1204, 523088, 243192256], [3, 1274, 563116, 256817960], [3, 1, 2, 3, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1494, trivial⟩

theorem t1497 : nodeE 11 [3, 1142, 493204, 232329608] [3, 1150, 502604, 234193912] [1, 3, 2, 2, 2, 2, 3, 2, 1, 1, 3] = true :=
  nodeE_split 11 (by decide) [([3, 1142, 493204, 232329608], [3, 1150, 502604, 234193912], [2, 1, 3, 2, 2, 2, 2, 3, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1496, trivial⟩

theorem t1503 : nodeE 8 [3, 1204, 523088, 243192256] [2, 968, 469480, 228165344] [3, 2, 2, 3, 2, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([3, 1204, 523088, 243192256], [4, 1448, 584680, 255813344], [0, 3, 2, 2, 3, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1502, trivial⟩

end SevenDeck.Order7.Run
