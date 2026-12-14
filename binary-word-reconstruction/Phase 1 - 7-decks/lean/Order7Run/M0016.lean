import Order7Split
import Order7Run.M0013

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t382 : nodeE 8 [3, 1182, 469764, 188177688] [3, 1148, 451480, 182135744] [2, 1, 3, 1, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t386 : nodeE 8 [3, 1146, 446436, 176828616] [3, 1146, 447372, 178614504] [2, 3, 0, 2, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t387 : nodeE 8 [4, 1418, 520420, 196952264] [3, 1146, 447372, 178614504] [3, 3, 0, 2, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t389 : nodeE 8 [4, 1452, 540072, 205481232] [4, 1418, 521356, 198738152] [1, 4, 0, 2, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t392 : nodeE 8 [3, 1112, 426784, 168299648] [3, 1110, 424044, 167265432] [3, 1, 1, 2, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t394 : nodeE 9 [2, 840, 352800, 148176000] [3, 1076, 404392, 158736464] [2, 1, 2, 1, 2, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t396 : nodeE 8 [2, 840, 352800, 148176000] [2, 804, 330408, 138612816] [2, 2, 1, 2, 4, 1, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
