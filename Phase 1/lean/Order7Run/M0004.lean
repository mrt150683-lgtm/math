import Order7Split
import Order7Run.M0001

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t98 : nodeE 7 [3, 1148, 451480, 182135744] [1, 506, 256036, 129554216] [3, 2, 3, 2, 3, 1, 2] = true :=
  by decide +kernel

theorem t100 : nodeE 8 [3, 1184, 474808, 193484816] [3, 1118, 443308, 186859448] [2, 0, 3, 3, 2, 3, 1, 2] = true :=
  by decide +kernel

theorem t102 : nodeE 8 [3, 1184, 474808, 193484816] [3, 1084, 423656, 178330480] [1, 1, 3, 3, 2, 3, 1, 2] = true :=
  by decide +kernel

theorem t105 : nodeE 6 [2, 842, 357844, 153483128] [2, 848, 373000, 169555904] [1, 3, 2, 3, 1, 2] = true :=
  by decide +kernel

theorem t107 : nodeE 8 [4, 1494, 576228, 228478776] [3, 1190, 489964, 209557592] [3, 2, 0, 4, 2, 3, 1, 2] = true :=
  by decide +kernel

theorem t109 : nodeE 8 [4, 1528, 595880, 237007744] [4, 1462, 563948, 229681240] [1, 3, 0, 4, 2, 3, 1, 2] = true :=
  by decide +kernel

theorem t112 : nodeE 9 [3, 1222, 502244, 208355128] [4, 1394, 524236, 212032520] [1, 2, 1, 1, 4, 2, 3, 1, 2] = true :=
  by decide +kernel

theorem t115 : nodeE 7 [3, 1222, 502244, 208355128] [4, 1460, 560272, 226861136] [0, 1, 4, 2, 3, 1, 2] = true :=
  by decide +kernel

theorem t117 : nodeE 8 [3, 1222, 502244, 208355128] [5, 1662, 591276, 227106744] [0, 0, 2, 4, 2, 3, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
