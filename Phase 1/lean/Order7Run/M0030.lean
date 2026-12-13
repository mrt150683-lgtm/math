import Order7Split
import Order7Run.M0027

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t693 : nodeE 8 [3, 1040, 381064, 147387392] [3, 1104, 410328, 154091376] [3, 3, 0, 2, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t696 : nodeE 9 [3, 974, 345028, 132558776] [3, 1068, 387000, 142742304] [3, 3, 1, 1, 2, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t699 : nodeE 7 [1, 462, 213444, 98611128] [2, 762, 293364, 114089688] [2, 1, 2, 1, 3, 2, 2] = true :=
  by decide +kernel

theorem t703 : nodeE 8 [5, 1618, 548684, 196163656] [4, 1444, 522728, 189747376] [4, 4, 0, 0, 2, 3, 2, 2] = true :=
  by decide +kernel

theorem t706 : nodeE 8 [2, 734, 287428, 118734776] [3, 1102, 405764, 149745688] [3, 2, 1, 0, 2, 3, 2, 2] = true :=
  by decide +kernel

theorem t708 : nodeE 7 [2, 768, 307080, 127263744] [3, 1102, 405764, 149745688] [3, 1, 0, 2, 3, 2, 2] = true :=
  by decide +kernel

theorem t710 : nodeE 7 [1, 462, 213444, 98611128] [3, 1066, 382436, 138396616] [1, 2, 0, 2, 3, 2, 2] = true :=
  by decide +kernel

theorem t715 : nodeE 8 [4, 1502, 594508, 245998520] [4, 1600, 641600, 257920000] [3, 3, 2, 0, 0, 4, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
