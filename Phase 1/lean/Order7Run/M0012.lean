import Order7Split
import Order7Run.M0009

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t298 : nodeE 7 [4, 1562, 614164, 243049688] [2, 924, 426888, 197222256] [2, 3, 3, 4, 0, 2, 2] = true :=
  by decide +kernel

theorem t300 : nodeE 7 [5, 1904, 731128, 283051376] [4, 1536, 614160, 254527488] [0, 4, 3, 4, 0, 2, 2] = true :=
  by decide +kernel

theorem t303 : nodeE 7 [5, 1906, 735236, 286572616] [3, 1266, 543852, 237223944] [3, 1, 4, 4, 0, 2, 2] = true :=
  by decide +kernel

theorem t305 : nodeE 8 [4, 1600, 641600, 257920000] [4, 1502, 594508, 245998520] [1, 1, 2, 4, 4, 0, 2, 2] = true :=
  by decide +kernel

theorem t307 : nodeE 7 [4, 1600, 641600, 257920000] [4, 1536, 614160, 254527488] [0, 2, 4, 4, 0, 2, 2] = true :=
  by decide +kernel

theorem t309 : nodeE 6 [5, 1942, 758564, 297921688] [2, 924, 426888, 197222256] [3, 4, 4, 0, 2, 2] = true :=
  by decide +kernel

theorem t313 : nodeE 7 [3, 1066, 382436, 138396616] [1, 462, 213444, 98611128] [3, 2, 4, 2, 1, 2, 2] = true :=
  by decide +kernel

theorem t315 : nodeE 8 [3, 1102, 405764, 149745688] [2, 734, 287428, 118734776] [1, 2, 3, 4, 2, 1, 2, 2] = true :=
  by decide +kernel

theorem t317 : nodeE 7 [3, 1102, 405764, 149745688] [2, 768, 307080, 127263744] [1, 3, 4, 2, 1, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
