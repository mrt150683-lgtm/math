import Order7Split
import Order7Run.M0058
import Order7Run.M0059
import Order7Run.M0127

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1352 : nodeE 6 [3, 1352, 625504, 297156608] [3, 1430, 682924, 326776472] [2, 3, 3, 0, 1, 3] = true :=
  nodeE_split 6 (by decide) [([5, 1964, 812776, 354461840], [3, 1430, 682924, 326776472], [4, 2, 3, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1351, trivial⟩

theorem t1354 : nodeE 7 [4, 1694, 742468, 337158296] [3, 1430, 682924, 326776472] [2, 3, 3, 3, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1694, 742468, 337158296], [3, 1430, 682924, 326776472], [2, 2, 3, 3, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1353, trivial⟩

theorem t1356 : nodeE 8 [5, 2000, 836104, 365810912] [4, 1702, 756908, 346900120] [1, 3, 3, 3, 3, 0, 1, 3] = true :=
  nodeE_split 8 (by decide) [([5, 2000, 836104, 365810912], [5, 1942, 814508, 360724120], [1, 1, 3, 3, 3, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1355, trivial⟩

theorem t1360 : nodeE 7 [5, 2036, 859432, 377159984] [5, 2042, 870196, 384081704] [0, 4, 3, 3, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2308, 933416, 397283632], [5, 2042, 870196, 384081704], [3, 0, 4, 3, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1359, trivial⟩

theorem t1362 : nodeE 7 [5, 2036, 859432, 377159984] [4, 1736, 776560, 355429088] [1, 4, 3, 3, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2036, 859432, 377159984], [5, 2008, 850544, 375552736], [1, 1, 4, 3, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1361, trivial⟩

theorem t1366 : nodeE 7 [5, 2038, 863540, 380681224] [4, 1772, 799888, 366778160] [3, 1, 4, 3, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2038, 863540, 380681224], [4, 1772, 799888, 366778160], [2, 3, 1, 4, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1365, trivial⟩

theorem t1370 : nodeE 7 [4, 1732, 769904, 352028608] [4, 1736, 776560, 355429088] [1, 2, 4, 3, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1732, 769904, 352028608], [4, 1736, 776560, 355429088], [2, 1, 2, 4, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1369, trivial⟩

theorem t1372 : nodeE 8 [4, 1732, 769904, 352028608] [4, 1702, 756908, 346900120] [1, 2, 2, 4, 3, 0, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1732, 769904, 352028608], [5, 1942, 814508, 360724120], [1, 1, 2, 2, 4, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1371, trivial⟩

end SevenDeck.Order7.Run
