import Order7Split
import Order7Run.M0014

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t399 : nodeE 7 [2, 840, 352800, 148176000] [3, 1074, 400716, 155916360] [0, 2, 2, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t402 : nodeE 7 [3, 1220, 497200, 203048000] [5, 1758, 634644, 235919736] [0, 0, 3, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t407 : nodeE 7 [4, 1444, 522728, 189747376] [2, 840, 352800, 148176000] [2, 4, 4, 0, 2, 2, 2] = true :=
  by decide +kernel

theorem t411 : nodeE 7 [3, 990, 327564, 108655992] [1, 420, 176400, 74088000] [3, 4, 2, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t414 : nodeE 8 [3, 992, 331672, 112177232] [2, 692, 250384, 94211648] [1, 4, 2, 3, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t416 : nodeE 7 [2, 686, 238036, 83524616] [1, 420, 176400, 74088000] [3, 2, 3, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t418 : nodeE 8 [3, 994, 335348, 114997336] [2, 726, 270036, 102740616] [3, 1, 3, 3, 1, 2, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
