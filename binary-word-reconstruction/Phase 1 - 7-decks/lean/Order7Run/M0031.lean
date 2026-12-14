import Order7Split
import Order7Run.M0028

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t717 : nodeE 7 [4, 1536, 614160, 254527488] [4, 1600, 641600, 257920000] [4, 2, 0, 0, 4, 2, 2] = true :=
  by decide +kernel

theorem t719 : nodeE 7 [3, 1266, 543852, 237223944] [5, 1906, 735236, 286572616] [1, 3, 0, 0, 4, 2, 2] = true :=
  by decide +kernel

theorem t721 : nodeE 6 [2, 924, 426888, 197222256] [5, 1942, 758564, 297921688] [1, 0, 0, 4, 2, 2] = true :=
  by decide +kernel

theorem t723 : nodeE 7 [4, 1536, 614160, 254527488] [5, 1904, 731128, 283051376] [4, 0, 1, 0, 4, 2, 2] = true :=
  by decide +kernel

theorem t725 : nodeE 7 [2, 924, 426888, 197222256] [4, 1562, 614164, 243049688] [2, 1, 1, 0, 4, 2, 2] = true :=
  by decide +kernel

theorem t731 : nodeE 7 [6, 2220, 849072, 336605136] [3, 1344, 603288, 271310256] [4, 3, 4, 1, 0, 3, 2] = true :=
  by decide +kernel

theorem t732 : nodeE 7 [5, 1914, 755436, 307952520] [3, 1344, 603288, 271310256] [3, 3, 4, 1, 0, 3, 2] = true :=
  by decide +kernel

theorem t734 : nodeE 8 [5, 1950, 778764, 319301592] [4, 1650, 696924, 299962872] [2, 1, 4, 4, 1, 0, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
