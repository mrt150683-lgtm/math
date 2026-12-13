import Order7Split
import Order7Run.M0010

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t319 : nodeE 8 [4, 1444, 522728, 189747376] [5, 1618, 548684, 196163656] [0, 0, 4, 4, 2, 1, 2, 2] = true :=
  by decide +kernel

theorem t324 : nodeE 9 [3, 1068, 387000, 142742304] [3, 974, 345028, 132558776] [1, 1, 3, 3, 2, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t327 : nodeE 7 [2, 762, 293364, 114089688] [1, 462, 213444, 98611128] [2, 3, 2, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t329 : nodeE 8 [3, 1104, 410328, 154091376] [3, 1040, 381064, 147387392] [1, 1, 4, 2, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t331 : nodeE 8 [3, 1104, 410328, 154091376] [3, 1006, 361412, 138858424] [0, 2, 4, 2, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t335 : nodeE 8 [3, 1106, 414436, 157612616] [2, 804, 330408, 138612816] [2, 3, 1, 3, 3, 1, 2, 2] = true :=
  by decide +kernel

theorem t337 : nodeE 7 [4, 1412, 508072, 186265232] [2, 804, 330408, 138612816] [4, 1, 3, 3, 1, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
