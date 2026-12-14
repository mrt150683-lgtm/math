import Order7Split
import Order7Run.M0011

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t339 : nodeE 9 [2, 800, 320800, 128960000] [2, 768, 307080, 127263744] [2, 2, 1, 2, 3, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t342 : nodeE 11 [2, 800, 320800, 128960000] [3, 974, 345028, 132558776] [2, 2, 1, 1, 2, 2, 3, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t348 : nodeE 8 [3, 1142, 437764, 168961688] [4, 1346, 474700, 176040008] [1, 0, 3, 3, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t352 : nodeE 8 [3, 1180, 465200, 183832000] [3, 1146, 447372, 178614504] [2, 2, 0, 4, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t354 : nodeE 7 [3, 1180, 465200, 183832000] [4, 1452, 541008, 207267120] [1, 0, 4, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t356 : nodeE 8 [3, 1180, 465200, 183832000] [4, 1416, 517680, 195918048] [2, 0, 1, 4, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t358 : nodeE 8 [3, 1180, 465200, 183832000] [5, 1654, 572012, 207512728] [0, 1, 1, 4, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t363 : nodeE 7 [5, 1794, 657036, 245482920] [3, 1222, 502244, 208355128] [4, 3, 0, 4, 1, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
