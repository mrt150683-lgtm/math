import Order7Split
import Order7Run.M0002

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t122 : nodeE 7 [5, 1872, 717408, 281355120] [3, 1266, 544836, 239298216] [3, 4, 0, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t125 : nodeE 7 [3, 1188, 483480, 201351744] [2, 886, 400436, 184426216] [3, 2, 1, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t126 : nodeE 7 [4, 1494, 577116, 230004360] [2, 886, 400436, 184426216] [4, 2, 1, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t128 : nodeE 8 [4, 1496, 580792, 232824464] [3, 1192, 494072, 213078832] [3, 1, 3, 1, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t130 : nodeE 8 [3, 1224, 506808, 212700816] [3, 1158, 474420, 204549864] [1, 2, 3, 1, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t133 : nodeE 8 [4, 1566, 623772, 252702504] [4, 1498, 587708, 241731448] [2, 0, 4, 1, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t137 : nodeE 8 [4, 1494, 577116, 230004360] [3, 1190, 489964, 209557592] [2, 4, 0, 2, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t140 : nodeE 9 [2, 882, 389844, 172699128] [2, 848, 373000, 169555904] [2, 2, 2, 1, 2, 3, 3, 1, 2] = true :=
  by decide +kernel

theorem t142 : nodeE 9 [3, 1154, 463828, 192822776] [4, 1328, 488200, 197203904] [0, 3, 2, 1, 2, 3, 3, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
