import Order7Split
import Order7Run.M0060

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1453 : nodeE 8 [4, 1436, 565960, 245625488] [2, 968, 469480, 228165344] [3, 4, 2, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1456 : nodeE 9 [4, 1438, 569636, 248445592] [2, 968, 469480, 228165344] [2, 4, 2, 3, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1459 : nodeE 10 [4, 1410, 559404, 246111912] [3, 1208, 527080, 241989344] [3, 1, 2, 3, 3, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1461 : nodeE 12 [3, 1200, 515304, 236850912] [4, 1306, 526940, 237990328] [1, 1, 2, 2, 2, 3, 3, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1466 : nodeE 9 [4, 1472, 589288, 256974560] [4, 1448, 584680, 255813344] [0, 3, 3, 3, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1469 : nodeE 8 [4, 1506, 608940, 265503528] [3, 1240, 543464, 248288992] [1, 4, 3, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1472 : nodeE 9 [4, 1476, 596232, 262023984] [3, 1274, 563116, 256817960] [3, 2, 1, 4, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
