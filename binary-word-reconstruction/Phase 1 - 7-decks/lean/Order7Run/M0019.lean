import Order7Split
import Order7Run.M0016

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t442 : nodeE 8 [3, 1066, 382436, 138396616] [3, 1034, 367348, 134213336] [1, 3, 1, 4, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t445 : nodeE 8 [3, 1032, 362784, 129867648] [3, 1032, 363672, 131393232] [3, 0, 2, 4, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t447 : nodeE 9 [2, 760, 288800, 109744000] [3, 998, 344020, 122864264] [2, 1, 1, 2, 4, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t449 : nodeE 9 [2, 760, 288800, 109744000] [3, 966, 327636, 116564616] [1, 2, 1, 2, 4, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t455 : nodeE 10 [2, 648, 210600, 68654304] [2, 590, 188500, 64133000] [1, 2, 2, 3, 3, 1, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t459 : nodeE 8 [3, 954, 304236, 97306920] [2, 652, 218384, 74995648] [1, 4, 3, 1, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t461 : nodeE 7 [1, 342, 116964, 40001688] [1, 380, 144400, 54872000] [2, 3, 1, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t463 : nodeE 9 [3, 924, 291528, 93827376] [2, 686, 238036, 83524616] [3, 2, 1, 4, 1, 2, 2, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
