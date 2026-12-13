import Order7Split
import Order7Run.M0052

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1271 : nodeE 7 [3, 1434, 694548, 340895736] [5, 2076, 890400, 393983808] [2, 0, 1, 3, 3, 0, 3] = true :=
  by decide +kernel

theorem t1272 : nodeE 7 [4, 1740, 788184, 369548352] [5, 2076, 890400, 393983808] [3, 0, 1, 3, 3, 0, 3] = true :=
  by decide +kernel

theorem t1274 : nodeE 7 [3, 1434, 694548, 340895736] [5, 2040, 867072, 382634736] [1, 1, 1, 3, 3, 0, 3] = true :=
  by decide +kernel

theorem t1279 : nodeE 8 [7, 2702, 1109812, 482849432] [5, 2232, 1009272, 462156432] [3, 4, 3, 1, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1282 : nodeE 8 [7, 2704, 1113488, 485669536] [5, 2232, 1009272, 462156432] [4, 2, 4, 1, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1284 : nodeE 8 [6, 2466, 1059156, 474074856] [5, 2232, 1009272, 462156432] [2, 3, 4, 1, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1288 : nodeE 8 [5, 2054, 899212, 414195128] [4, 1852, 864872, 407284432] [3, 3, 2, 2, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1290 : nodeE 8 [5, 2088, 918864, 422724096] [5, 2124, 938856, 427408080] [1, 4, 2, 2, 0, 4, 0, 3] = true :=
  by decide +kernel

theorem t1293 : nodeE 8 [6, 2362, 996524, 445667848] [5, 2158, 958508, 435937048] [4, 1, 3, 2, 0, 4, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
