import Order7Split
import Order7Run.M0004
import Order7Run.M0005
import Order7Run.M0088

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t108 : nodeE 7 [3, 1222, 502244, 208355128] [3, 1190, 489964, 209557592] [2, 0, 4, 2, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1494, 576228, 228478776], [3, 1190, 489964, 209557592], [3, 2, 0, 4, 2, 3, 1, 2])]
    (by decide +kernel) ⟨t107, trivial⟩

theorem t110 : nodeE 7 [4, 1528, 595880, 237007744] [3, 1190, 489964, 209557592] [3, 0, 4, 2, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1528, 595880, 237007744], [4, 1462, 563948, 229681240], [1, 3, 0, 4, 2, 3, 1, 2])]
    (by decide +kernel) ⟨t109, trivial⟩

theorem t113 : nodeE 8 [3, 1222, 502244, 208355128] [3, 1154, 466636, 198208520] [2, 1, 1, 4, 2, 3, 1, 2] = true :=
  nodeE_split 8 (by decide) [([3, 1222, 502244, 208355128], [4, 1394, 524236, 212032520], [1, 2, 1, 1, 4, 2, 3, 1, 2])]
    (by decide +kernel) ⟨t112, trivial⟩

theorem t118 : nodeE 7 [3, 1222, 502244, 208355128] [3, 1118, 443308, 186859448] [0, 2, 4, 2, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1222, 502244, 208355128], [5, 1662, 591276, 227106744], [0, 0, 2, 4, 2, 3, 1, 2])]
    (by decide +kernel) ⟨t117, trivial⟩

theorem t123 : nodeE 6 [4, 1566, 623772, 252702504] [3, 1266, 544836, 239298216] [4, 0, 3, 3, 1, 2] = true :=
  nodeE_split 6 (by decide) [([5, 1872, 717408, 281355120], [3, 1266, 544836, 239298216], [3, 4, 0, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t122, trivial⟩

theorem t127 : nodeE 6 [2, 882, 389844, 172699128] [2, 886, 400436, 184426216] [2, 1, 3, 3, 1, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1188, 483480, 201351744], [2, 886, 400436, 184426216], [3, 2, 1, 3, 3, 1, 2]), ([4, 1494, 577116, 230004360], [2, 886, 400436, 184426216], [4, 2, 1, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t125, t126, trivial⟩

theorem t129 : nodeE 7 [3, 1224, 506808, 212700816] [3, 1192, 494072, 213078832] [1, 3, 1, 3, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1496, 580792, 232824464], [3, 1192, 494072, 213078832], [3, 1, 3, 1, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t128, trivial⟩

theorem t131 : nodeE 7 [3, 1224, 506808, 212700816] [2, 886, 400436, 184426216] [2, 3, 1, 3, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1224, 506808, 212700816], [3, 1158, 474420, 204549864], [1, 2, 3, 1, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t130, trivial⟩

theorem t134 : nodeE 7 [4, 1566, 623772, 252702504] [4, 1498, 587708, 241731448] [0, 4, 1, 3, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1566, 623772, 252702504], [4, 1498, 587708, 241731448], [2, 0, 4, 1, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t133, trivial⟩

theorem t138 : nodeE 7 [4, 1494, 577116, 230004360] [3, 1190, 489964, 209557592] [4, 0, 2, 3, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1494, 577116, 230004360], [3, 1190, 489964, 209557592], [2, 4, 0, 2, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t137, trivial⟩

end SevenDeck.Order7.Run
