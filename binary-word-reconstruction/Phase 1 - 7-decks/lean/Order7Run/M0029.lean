import Order7Split
import Order7Run.M0026

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t671 : nodeE 7 [4, 1452, 541008, 207267120] [3, 1180, 465200, 183832000] [3, 4, 0, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t674 : nodeE 8 [4, 1346, 474700, 176040008] [3, 1142, 437764, 168961688] [3, 4, 1, 1, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t677 : nodeE 11 [3, 974, 345028, 132558776] [2, 800, 320800, 128960000] [2, 2, 3, 3, 2, 2, 1, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t682 : nodeE 9 [2, 768, 307080, 127263744] [2, 800, 320800, 128960000] [2, 2, 3, 2, 1, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t686 : nodeE 8 [2, 804, 330408, 138612816] [3, 1106, 414436, 157612616] [2, 1, 3, 1, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t688 : nodeE 7 [2, 804, 330408, 138612816] [4, 1412, 508072, 186265232] [0, 3, 1, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t691 : nodeE 8 [3, 1006, 361412, 138858424] [3, 1104, 410328, 154091376] [4, 2, 0, 2, 1, 3, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
