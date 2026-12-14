import Order7Split
import Order7Run.M0025

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t650 : nodeE 8 [2, 842, 357844, 153483128] [3, 1112, 426784, 168299648] [1, 2, 2, 3, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t653 : nodeE 7 [3, 1184, 474808, 193484816] [4, 1452, 540072, 205481232] [0, 3, 3, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t656 : nodeE 8 [3, 1222, 502244, 208355128] [4, 1524, 586728, 228179376] [2, 2, 0, 4, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t658 : nodeE 7 [3, 1222, 502244, 208355128] [5, 1830, 680364, 256831992] [1, 0, 4, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t660 : nodeE 7 [3, 1222, 502244, 208355128] [5, 1794, 657036, 245482920] [0, 1, 4, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t664 : nodeE 8 [5, 1654, 572012, 207512728] [3, 1180, 465200, 183832000] [4, 3, 3, 0, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t666 : nodeE 8 [4, 1416, 517680, 195918048] [3, 1180, 465200, 183832000] [2, 4, 3, 0, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t669 : nodeE 8 [3, 1146, 447372, 178614504] [3, 1180, 465200, 183832000] [2, 2, 4, 0, 1, 3, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
