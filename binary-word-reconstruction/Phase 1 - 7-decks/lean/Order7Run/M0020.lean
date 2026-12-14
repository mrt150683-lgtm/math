import Order7Split
import Order7Run.M0017

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t466 : nodeE 9 [4, 1164, 349128, 107651376] [3, 924, 292368, 95119296] [4, 0, 2, 4, 1, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t468 : nodeE 9 [2, 684, 233928, 80003376] [2, 652, 218384, 74995648] [2, 1, 2, 4, 1, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t473 : nodeE 10 [2, 578, 167620, 48776264] [1, 342, 116964, 40001688] [2, 2, 3, 3, 1, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t475 : nodeE 9 [3, 818, 225220, 62600264] [1, 342, 116964, 40001688] [3, 3, 3, 1, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t477 : nodeE 9 [3, 850, 241604, 68899912] [2, 582, 174564, 53825688] [1, 4, 3, 1, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t480 : nodeE 9 [2, 612, 187272, 57305232] [2, 582, 174564, 53825688] [1, 2, 4, 1, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t484 : nodeE 10 [3, 722, 175684, 43208648] [1, 306, 93636, 28652616] [3, 3, 3, 1, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t488 : nodeE 10 [2, 450, 101700, 23085000] [1, 272, 73984, 20123648] [3, 3, 1, 2, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
