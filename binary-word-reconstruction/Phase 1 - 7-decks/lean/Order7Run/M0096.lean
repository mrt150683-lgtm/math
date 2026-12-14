import Order7Split
import Order7Run.M0010
import Order7Run.M0011
import Order7Run.M0093

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t254 : nodeE 7 [3, 1266, 543852, 237223944] [3, 1266, 544836, 239298216] [2, 3, 0, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1266, 543852, 237223944], [3, 1266, 544836, 239298216], [2, 2, 3, 0, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t253, trivial⟩

theorem t256 : nodeE 7 [4, 1572, 637488, 265876560] [3, 1266, 544836, 239298216] [3, 3, 0, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1572, 637488, 265876560], [4, 1538, 618820, 259421864], [1, 3, 3, 0, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t255, trivial⟩

theorem t259 : nodeE 7 [4, 1608, 660816, 277225632] [5, 1878, 732108, 296603448] [0, 4, 0, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1880, 734800, 297349280], [5, 1878, 732108, 296603448], [3, 0, 4, 0, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t258, trivial⟩

theorem t261 : nodeE 7 [4, 1608, 660816, 277225632] [4, 1572, 638472, 267950832] [1, 4, 0, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1608, 660816, 277225632], [5, 1844, 712456, 288074480], [1, 1, 4, 0, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t260, trivial⟩

theorem t265 : nodeE 7 [4, 1536, 614160, 254527488] [4, 1570, 634364, 264429592] [4, 0, 1, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1808, 688144, 274651136], [4, 1570, 634364, 264429592], [3, 4, 0, 1, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t264, trivial⟩

theorem t268 : nodeE 7 [2, 924, 426888, 197222256] [3, 1228, 517400, 224427904] [2, 1, 1, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1468, 574856, 237469552], [3, 1228, 517400, 224427904], [4, 2, 1, 1, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t267, trivial⟩

theorem t270 : nodeE 7 [3, 1230, 520524, 225874872] [3, 1228, 517400, 224427904] [3, 1, 1, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1230, 520524, 225874872], [3, 1228, 517400, 224427904], [2, 3, 1, 1, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t269, trivial⟩

theorem t273 : nodeE 7 [2, 924, 426888, 197222256] [3, 1192, 494072, 213078832] [1, 2, 1, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([2, 924, 426888, 197222256], [3, 1192, 494072, 213078832], [2, 1, 2, 1, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t272, trivial⟩

end SevenDeck.Order7.Run
