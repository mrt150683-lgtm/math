import Order7Split
import Order7Run.M0003

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t145 : nodeE 8 [3, 1188, 483480, 201351744] [3, 1120, 446984, 189679552] [1, 3, 1, 2, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t148 : nodeE 8 [3, 1154, 463828, 192822776] [3, 1118, 443308, 186859448] [3, 0, 2, 2, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t150 : nodeE 9 [2, 882, 389844, 172699128] [3, 1084, 423656, 178330480] [2, 1, 1, 2, 2, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t152 : nodeE 8 [2, 882, 389844, 172699128] [2, 812, 349672, 158206832] [2, 1, 2, 2, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t156 : nodeE 8 [4, 1534, 608228, 247694776] [4, 1496, 583600, 238210208] [3, 1, 0, 3, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t158 : nodeE 7 [3, 1262, 534244, 227571128] [3, 1190, 489964, 209557592] [2, 0, 3, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t162 : nodeE 8 [5, 1880, 733864, 295563392] [4, 1608, 661800, 279299904] [3, 3, 1, 0, 4, 3, 1, 2] = true :=
  by decide +kernel

theorem t164 : nodeE 8 [5, 1914, 753516, 304092360] [5, 1880, 735784, 299423552] [1, 4, 1, 0, 4, 3, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
