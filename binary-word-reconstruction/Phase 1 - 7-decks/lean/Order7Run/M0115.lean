import Order7Split
import Order7Run.M0037
import Order7Run.M0038
import Order7Run.M0039
import Order7Run.M0112

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t880 : nodeE 8 [2, 848, 373000, 169555904] [3, 1154, 463828, 192822776] [1, 2, 3, 2, 1, 1, 3, 2] = true :=
  nodeE_split 8 (by decide) [([4, 1328, 488200, 197203904], [3, 1154, 463828, 192822776], [4, 1, 2, 3, 2, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t879, trivial⟩

theorem t882 : nodeE 8 [2, 848, 373000, 169555904] [2, 882, 389844, 172699128] [2, 2, 3, 2, 1, 1, 3, 2] = true :=
  nodeE_split 8 (by decide) [([2, 848, 373000, 169555904], [2, 882, 389844, 172699128], [2, 2, 2, 3, 2, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t881, trivial⟩

theorem t886 : nodeE 7 [3, 1190, 489964, 209557592] [4, 1494, 577116, 230004360] [0, 4, 2, 1, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1190, 489964, 209557592], [4, 1494, 577116, 230004360], [2, 0, 4, 2, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t885, trivial⟩

theorem t890 : nodeE 7 [4, 1498, 587708, 241731448] [4, 1566, 623772, 252702504] [4, 0, 3, 1, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1498, 587708, 241731448], [4, 1566, 623772, 252702504], [2, 4, 0, 3, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t889, trivial⟩

theorem t893 : nodeE 7 [2, 886, 400436, 184426216] [3, 1224, 506808, 212700816] [2, 1, 3, 1, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1158, 474420, 204549864], [3, 1224, 506808, 212700816], [3, 2, 1, 3, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t892, trivial⟩

theorem t895 : nodeE 7 [3, 1192, 494072, 213078832] [3, 1224, 506808, 212700816] [3, 1, 3, 1, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1192, 494072, 213078832], [4, 1496, 580792, 232824464], [1, 3, 1, 3, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t894, trivial⟩

theorem t899 : nodeE 6 [2, 886, 400436, 184426216] [2, 882, 389844, 172699128] [2, 3, 1, 1, 3, 2] = true :=
  nodeE_split 6 (by decide) [([2, 886, 400436, 184426216], [3, 1188, 483480, 201351744], [1, 2, 3, 1, 1, 3, 2]), ([2, 886, 400436, 184426216], [4, 1494, 577116, 230004360], [0, 2, 3, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t897, t898, trivial⟩

theorem t902 : nodeE 6 [3, 1266, 544836, 239298216] [4, 1566, 623772, 252702504] [0, 4, 1, 1, 3, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1266, 544836, 239298216], [5, 1872, 717408, 281355120], [1, 0, 4, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t901, trivial⟩

theorem t906 : nodeE 7 [3, 1118, 443308, 186859448] [3, 1222, 502244, 208355128] [4, 2, 0, 2, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1662, 591276, 227106744], [3, 1222, 502244, 208355128], [4, 4, 2, 0, 2, 1, 3, 2])]
    (by decide +kernel) ⟨t905, trivial⟩

theorem t909 : nodeE 8 [3, 1154, 466636, 198208520] [3, 1222, 502244, 208355128] [2, 3, 3, 0, 2, 1, 3, 2] = true :=
  nodeE_split 8 (by decide) [([4, 1394, 524236, 212032520], [3, 1222, 502244, 208355128], [3, 2, 3, 3, 0, 2, 1, 3, 2])]
    (by decide +kernel) ⟨t908, trivial⟩

end SevenDeck.Order7.Run
