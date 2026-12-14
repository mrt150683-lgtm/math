import Order7Split
import Order7Run.M0020

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t552 : nodeE 9 [2, 652, 218384, 74995648] [2, 684, 233928, 80003376] [2, 3, 2, 0, 3, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t554 : nodeE 9 [3, 924, 292368, 95119296] [4, 1164, 349128, 107651376] [0, 4, 2, 0, 3, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t557 : nodeE 9 [2, 686, 238036, 83524616] [3, 924, 291528, 93827376] [1, 2, 3, 0, 3, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t561 : nodeE 8 [2, 652, 218384, 74995648] [3, 954, 304236, 97306920] [3, 0, 1, 3, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t563 : nodeE 10 [2, 590, 188500, 64133000] [2, 648, 210600, 68654304] [3, 2, 2, 1, 1, 3, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t567 : nodeE 7 [1, 380, 144400, 54872000] [1, 342, 116964, 40001688] [2, 1, 3, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t570 : nodeE 5 [2, 760, 288800, 109744000] [] [4, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t572 : nodeE 9 [3, 966, 327636, 116564616] [2, 760, 288800, 109744000] [3, 2, 3, 2, 0, 3, 2, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
