import Order7Split
import Order7Run.M0032
import Order7Run.M0033
import Order7Run.M0107

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t749 : nodeE 7 [2, 886, 400436, 184426216] [2, 924, 426888, 197222256] [2, 2, 3, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1158, 474420, 204549864], [2, 924, 426888, 197222256], [3, 2, 2, 3, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t748, trivial⟩

theorem t751 : nodeE 7 [3, 1192, 494072, 213078832] [2, 924, 426888, 197222256] [3, 2, 3, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1192, 494072, 213078832], [2, 924, 426888, 197222256], [2, 3, 2, 3, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t750, trivial⟩

theorem t754 : nodeE 7 [3, 1228, 517400, 224427904] [3, 1230, 520524, 225874872] [1, 3, 3, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1228, 517400, 224427904], [3, 1230, 520524, 225874872], [2, 1, 3, 3, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t753, trivial⟩

theorem t756 : nodeE 7 [3, 1228, 517400, 224427904] [2, 924, 426888, 197222256] [2, 3, 3, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1228, 517400, 224427904], [4, 1468, 574856, 237469552], [0, 2, 3, 3, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t755, trivial⟩

theorem t759 : nodeE 7 [4, 1570, 634364, 264429592] [4, 1536, 614160, 254527488] [0, 4, 3, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1570, 634364, 264429592], [5, 1808, 688144, 274651136], [1, 0, 4, 3, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t758, trivial⟩

theorem t763 : nodeE 7 [4, 1572, 638472, 267950832] [4, 1608, 660816, 277225632] [3, 0, 4, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1844, 712456, 288074480], [4, 1608, 660816, 277225632], [3, 3, 0, 4, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t762, trivial⟩

theorem t765 : nodeE 7 [5, 1878, 732108, 296603448] [4, 1608, 660816, 277225632] [4, 0, 4, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1878, 732108, 296603448], [5, 1880, 734800, 297349280], [1, 4, 0, 4, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t764, trivial⟩

theorem t768 : nodeE 7 [3, 1266, 544836, 239298216] [4, 1572, 637488, 265876560] [1, 1, 4, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1538, 618820, 259421864], [4, 1572, 637488, 265876560], [3, 1, 1, 4, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t767, trivial⟩

end SevenDeck.Order7.Run
