import Order7Split
import Order7Run.M0056
import Order7Run.M0057
import Order7Run.M0058
import Order7Run.M0126

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1312 : nodeE 6 [5, 2236, 1020392, 475162864] [6, 2536, 1098800, 487287808] [0, 4, 0, 4, 0, 3] = true :=
  nodeE_split 6 (by decide) [([5, 2236, 1020392, 475162864], [7, 2842, 1192436, 515940424], [1, 0, 4, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1311, trivial⟩

theorem t1316 : nodeE 7 [5, 2088, 918864, 422724096] [5, 2192, 977272, 442940432] [4, 2, 0, 1, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([7, 2632, 1066832, 462971392], [5, 2192, 977272, 442940432], [4, 4, 2, 0, 1, 4, 0, 3])]
    (by decide +kernel) ⟨t1315, trivial⟩

theorem t1319 : nodeE 7 [5, 2124, 942192, 434073168] [5, 2192, 977272, 442940432] [3, 3, 0, 1, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2124, 942192, 434073168], [5, 2192, 977272, 442940432], [2, 3, 3, 0, 1, 4, 0, 3])]
    (by decide +kernel) ⟨t1318, trivial⟩

theorem t1324 : nodeE 6 [5, 2160, 965520, 445422240] [5, 2192, 977272, 442940432] [4, 0, 1, 4, 0, 3] = true :=
  nodeE_split 6 (by decide) [([5, 2160, 965520, 445422240], [7, 2804, 1164544, 500245664], [0, 4, 0, 1, 4, 0, 3]), ([5, 2160, 965520, 445422240], [6, 2498, 1070908, 471593048], [1, 4, 0, 1, 4, 0, 3])]
    (by decide +kernel) ⟨t1322, t1323, trivial⟩

theorem t1327 : nodeE 7 [4, 1782, 825228, 394071480] [5, 2154, 949836, 428070120] [3, 1, 1, 1, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2054, 899212, 414195128], [5, 2154, 949836, 428070120], [3, 3, 1, 1, 1, 4, 0, 3])]
    (by decide +kernel) ⟨t1326, trivial⟩

theorem t1331 : nodeE 6 [3, 1476, 731592, 365418864] [4, 1812, 832872, 388068432] [2, 1, 1, 4, 0, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1476, 731592, 365418864], [5, 2118, 926508, 416721048], [1, 2, 1, 1, 4, 0, 3])]
    (by decide +kernel) ⟨t1330, trivial⟩

theorem t1335 : nodeE 6 [3, 1476, 731592, 365418864] [5, 2116, 922400, 413199808] [0, 2, 1, 4, 0, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1476, 731592, 365418864], [5, 2116, 922400, 413199808], [2, 0, 2, 1, 4, 0, 3])]
    (by decide +kernel) ⟨t1334, trivial⟩

theorem t1339 : nodeE 6 [3, 1476, 731592, 365418864] [6, 2456, 1034800, 448855808] [0, 0, 2, 4, 0, 3] = true :=
  nodeE_split 6 (by decide) [([4, 1782, 825228, 394071480], [6, 2456, 1034800, 448855808], [3, 0, 0, 2, 4, 0, 3])]
    (by decide +kernel) ⟨t1338, trivial⟩

theorem t1345 : nodeE 6 [5, 1996, 827432, 357943984] [3, 1430, 682924, 326776472] [4, 4, 2, 0, 1, 3] = true :=
  nodeE_split 6 (by decide) [([6, 2302, 921068, 386596600], [3, 1430, 682924, 326776472], [3, 4, 4, 2, 0, 1, 3])]
    (by decide +kernel) ⟨t1344, trivial⟩

theorem t1349 : nodeE 6 [4, 1656, 715032, 322287984] [3, 1430, 682924, 326776472] [4, 2, 3, 0, 1, 3] = true :=
  nodeE_split 6 (by decide) [([6, 2268, 902304, 379593216], [3, 1430, 682924, 326776472], [4, 4, 2, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1348, trivial⟩

end SevenDeck.Order7.Run
