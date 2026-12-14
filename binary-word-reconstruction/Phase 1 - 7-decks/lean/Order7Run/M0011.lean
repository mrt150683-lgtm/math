import Order7Split
import Order7Run.M0008

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t272 : nodeE 8 [2, 924, 426888, 197222256] [3, 1192, 494072, 213078832] [2, 1, 2, 1, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t274 : nodeE 8 [2, 924, 426888, 197222256] [3, 1158, 474420, 204549864] [1, 2, 2, 1, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t278 : nodeE 8 [4, 1468, 574856, 237469552] [4, 1496, 583600, 238210208] [4, 1, 0, 2, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t280 : nodeE 8 [2, 924, 426888, 197222256] [3, 1190, 489964, 209557592] [2, 2, 0, 2, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t283 : nodeE 7 [2, 924, 426888, 197222256] [4, 1460, 560272, 226861136] [0, 1, 2, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t287 : nodeE 8 [4, 1650, 696924, 299962872] [5, 1950, 778764, 319301592] [2, 3, 0, 0, 3, 4, 1, 2] = true :=
  by decide +kernel

theorem t289 : nodeE 7 [3, 1344, 603288, 271310256] [5, 1950, 778764, 319301592] [2, 0, 0, 3, 4, 1, 2] = true :=
  by decide +kernel

theorem t291 : nodeE 7 [3, 1344, 603288, 271310256] [6, 2220, 849072, 336605136] [0, 1, 0, 3, 4, 1, 2] = true :=
  by decide +kernel

theorem t292 : nodeE 7 [3, 1344, 603288, 271310256] [5, 1914, 755436, 307952520] [1, 1, 0, 3, 4, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
