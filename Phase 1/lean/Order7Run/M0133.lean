import Order7Split
import Order7Run.M0062
import Order7Run.M0063
import Order7Run.M0130

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1437 : nodeE 8 [4, 1654, 710468, 317942296] [4, 1660, 719864, 322376992] [1, 2, 3, 4, 1, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([5, 1894, 768068, 331766296], [4, 1660, 719864, 322376992], [3, 1, 2, 3, 4, 1, 1, 1, 3])]
    (by decide +kernel) ⟨t1436, trivial⟩

theorem t1439 : nodeE 9 [4, 1654, 710468, 317942296] [4, 1628, 703480, 316077344] [1, 2, 2, 3, 4, 1, 1, 1, 3] = true :=
  nodeE_split 9 (by decide) [([4, 1654, 710468, 317942296], [4, 1628, 703480, 316077344], [2, 1, 2, 2, 3, 4, 1, 1, 1, 3])]
    (by decide +kernel) ⟨t1438, trivial⟩

theorem t1444 : nodeE 7 [5, 1996, 827432, 357943984] [5, 2000, 833152, 359558576] [0, 4, 4, 1, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1996, 827432, 357943984], [5, 2000, 833152, 359558576], [2, 0, 4, 4, 1, 1, 1, 3])]
    (by decide +kernel) ⟨t1443, trivial⟩

theorem t1446 : nodeE 7 [5, 1996, 827432, 357943984] [4, 1694, 739516, 330905960] [1, 4, 4, 1, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1996, 827432, 357943984], [6, 2238, 887484, 371153256], [0, 1, 4, 4, 1, 1, 1, 3])]
    (by decide +kernel) ⟨t1445, trivial⟩

theorem t1451 : nodeE 6 [3, 1236, 538632, 248199984] [3, 1348, 613880, 283037344] [4, 1, 2, 1, 1, 3] = true :=
  nodeE_split 6 (by decide) [([5, 1848, 725904, 305505216], [3, 1348, 613880, 283037344], [4, 4, 1, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1450, trivial⟩

theorem t1454 : nodeE 7 [3, 1164, 491976, 225501840] [2, 968, 469480, 228165344] [4, 2, 2, 2, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1436, 565960, 245625488], [2, 968, 469480, 228165344], [3, 4, 2, 2, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1453, trivial⟩

theorem t1457 : nodeE 8 [4, 1438, 569636, 248445592] [2, 968, 469480, 228165344] [4, 2, 3, 2, 2, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1438, 569636, 248445592], [2, 968, 469480, 228165344], [2, 4, 2, 3, 2, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1456, trivial⟩

theorem t1460 : nodeE 9 [3, 1200, 515304, 236850912] [3, 1208, 527080, 241989344] [1, 2, 3, 3, 2, 2, 1, 1, 3] = true :=
  nodeE_split 9 (by decide) [([4, 1410, 559404, 246111912], [3, 1208, 527080, 241989344], [3, 1, 2, 3, 3, 2, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1459, trivial⟩

theorem t1462 : nodeE 11 [3, 1200, 515304, 236850912] [3, 1150, 502604, 234193912] [1, 2, 2, 2, 3, 3, 2, 2, 1, 1, 3] = true :=
  nodeE_split 11 (by decide) [([3, 1200, 515304, 236850912], [4, 1306, 526940, 237990328], [1, 1, 2, 2, 2, 3, 3, 2, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1461, trivial⟩

theorem t1467 : nodeE 8 [4, 1472, 589288, 256974560] [2, 968, 469480, 228165344] [3, 3, 3, 2, 2, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1472, 589288, 256974560], [4, 1448, 584680, 255813344], [0, 3, 3, 3, 2, 2, 1, 1, 3])]
    (by decide +kernel) ⟨t1466, trivial⟩

end SevenDeck.Order7.Run
