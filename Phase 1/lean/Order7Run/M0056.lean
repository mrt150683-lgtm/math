import Order7Split
import Order7Run.M0053

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1295 : nodeE 8 [4, 1818, 848556, 405420552] [5, 2124, 938856, 427408080] [1, 2, 3, 2, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1298 : nodeE 7 [5, 2160, 965520, 445422240] [6, 2464, 1052144, 464589664] [0, 4, 2, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1301 : nodeE 8 [6, 2468, 1063264, 477596096] [6, 2536, 1098800, 487287808] [2, 4, 0, 3, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1304 : nodeE 8 [5, 2128, 949976, 440414512] [5, 2194, 981836, 447286120] [3, 2, 1, 3, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1306 : nodeE 7 [5, 2162, 969628, 448943480] [5, 2194, 981836, 447286120] [3, 1, 3, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1308 : nodeE 7 [4, 1856, 875992, 420290864] [6, 2464, 1052144, 464589664] [0, 2, 3, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1311 : nodeE 7 [5, 2236, 1020392, 475162864] [7, 2842, 1192436, 515940424] [1, 0, 4, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1315 : nodeE 8 [7, 2632, 1066832, 462971392] [5, 2192, 977272, 442940432] [4, 4, 2, 0, 1, 4, 0, 3] = true :=
  by decide +kernel

theorem t1318 : nodeE 8 [5, 2124, 942192, 434073168] [5, 2192, 977272, 442940432] [2, 3, 3, 0, 1, 4, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
