import Order7Split
import Order7Run.M0034

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t860 : nodeE 8 [4, 1608, 661800, 279299904] [5, 1880, 733864, 295563392] [1, 1, 3, 4, 0, 1, 3, 2] = true :=
  by decide +kernel

theorem t865 : nodeE 8 [4, 1496, 583600, 238210208] [4, 1534, 608228, 247694776] [1, 3, 4, 1, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t867 : nodeE 7 [3, 1190, 489964, 209557592] [3, 1262, 534244, 227571128] [2, 4, 1, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t870 : nodeE 9 [3, 1084, 423656, 178330480] [2, 882, 389844, 172699128] [2, 3, 3, 2, 2, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t872 : nodeE 8 [2, 812, 349672, 158206832] [2, 882, 389844, 172699128] [2, 3, 2, 2, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t874 : nodeE 8 [3, 1118, 443308, 186859448] [3, 1154, 463828, 192822776] [1, 4, 2, 2, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t877 : nodeE 8 [3, 1120, 446984, 189679552] [3, 1188, 483480, 201351744] [3, 1, 3, 2, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t879 : nodeE 9 [4, 1328, 488200, 197203904] [3, 1154, 463828, 192822776] [4, 1, 2, 3, 2, 1, 1, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
