import Order7Split
import Order7Run.M0029

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t736 : nodeE 7 [5, 1950, 778764, 319301592] [3, 1344, 603288, 271310256] [2, 4, 4, 1, 0, 3, 2] = true :=
  by decide +kernel

theorem t740 : nodeE 7 [4, 1460, 560272, 226861136] [2, 924, 426888, 197222256] [4, 3, 2, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t742 : nodeE 8 [3, 1190, 489964, 209557592] [2, 924, 426888, 197222256] [2, 2, 4, 2, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t744 : nodeE 8 [4, 1496, 583600, 238210208] [4, 1468, 574856, 237469552] [0, 3, 4, 2, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t748 : nodeE 8 [3, 1158, 474420, 204549864] [2, 924, 426888, 197222256] [3, 2, 2, 3, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t750 : nodeE 8 [3, 1192, 494072, 213078832] [2, 924, 426888, 197222256] [2, 3, 2, 3, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t753 : nodeE 8 [3, 1228, 517400, 224427904] [3, 1230, 520524, 225874872] [2, 1, 3, 3, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t755 : nodeE 8 [3, 1228, 517400, 224427904] [4, 1468, 574856, 237469552] [0, 2, 3, 3, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t758 : nodeE 8 [4, 1570, 634364, 264429592] [5, 1808, 688144, 274651136] [1, 0, 4, 3, 2, 0, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
