import Order7Split
import Order7Run.M0035

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t881 : nodeE 9 [2, 848, 373000, 169555904] [2, 882, 389844, 172699128] [2, 2, 2, 3, 2, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t885 : nodeE 8 [3, 1190, 489964, 209557592] [4, 1494, 577116, 230004360] [2, 0, 4, 2, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t889 : nodeE 8 [4, 1498, 587708, 241731448] [4, 1566, 623772, 252702504] [2, 4, 0, 3, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t892 : nodeE 8 [3, 1158, 474420, 204549864] [3, 1224, 506808, 212700816] [3, 2, 1, 3, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t894 : nodeE 8 [3, 1192, 494072, 213078832] [4, 1496, 580792, 232824464] [1, 3, 1, 3, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t897 : nodeE 7 [2, 886, 400436, 184426216] [3, 1188, 483480, 201351744] [1, 2, 3, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t898 : nodeE 7 [2, 886, 400436, 184426216] [4, 1494, 577116, 230004360] [0, 2, 3, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t901 : nodeE 7 [3, 1266, 544836, 239298216] [5, 1872, 717408, 281355120] [1, 0, 4, 1, 1, 3, 2] = true :=
  by decide +kernel

theorem t905 : nodeE 8 [5, 1662, 591276, 227106744] [3, 1222, 502244, 208355128] [4, 4, 2, 0, 2, 1, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
