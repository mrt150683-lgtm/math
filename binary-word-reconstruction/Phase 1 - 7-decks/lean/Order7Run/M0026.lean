import Order7Split
import Order7Run.M0023

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t616 : nodeE 7 [2, 840, 352800, 148176000] [4, 1444, 522728, 189747376] [2, 0, 0, 4, 2, 2, 2] = true :=
  by decide +kernel

theorem t621 : nodeE 7 [5, 1758, 634644, 235919736] [3, 1220, 497200, 203048000] [4, 4, 1, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t624 : nodeE 7 [3, 1074, 400716, 155916360] [2, 840, 352800, 148176000] [4, 2, 2, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t626 : nodeE 9 [3, 1076, 404392, 158736464] [2, 840, 352800, 148176000] [2, 3, 2, 3, 2, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t628 : nodeE 8 [2, 804, 330408, 138612816] [2, 840, 352800, 148176000] [2, 2, 3, 2, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t630 : nodeE 8 [3, 1110, 424044, 167265432] [3, 1112, 426784, 168299648] [1, 3, 3, 2, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t633 : nodeE 8 [4, 1418, 521356, 198738152] [4, 1452, 540072, 205481232] [3, 0, 4, 2, 0, 3, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
