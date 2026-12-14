import Order7Split
import Order7Run.M0074
import Order7Run.M0075
import Order7Run.M0138

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1713 : nodeE 7 [6, 2266, 897740, 375247528] [4, 1764, 779688, 345398256] [4, 3, 4, 0, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2266, 897740, 375247528], [5, 2036, 853672, 365521904], [1, 4, 3, 4, 0, 0, 2, 3])]
    (by decide +kernel) ⟨t1712, trivial⟩

theorem t1716 : nodeE 7 [5, 1996, 827432, 357943984] [5, 2070, 873324, 374050872] [1, 4, 4, 0, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2268, 901416, 378067632], [5, 2070, 873324, 374050872], [3, 1, 4, 4, 0, 0, 2, 3])]
    (by decide +kernel) ⟨t1715, trivial⟩

theorem t1718 : nodeE 7 [5, 1996, 827432, 357943984] [4, 1764, 779688, 345398256] [2, 4, 4, 0, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1996, 827432, 357943984], [5, 2036, 853672, 365521904], [1, 2, 4, 4, 0, 0, 2, 3])]
    (by decide +kernel) ⟨t1717, trivial⟩

theorem t1723 : nodeE 7 [4, 1506, 608940, 265503528] [3, 1344, 603288, 271310256] [4, 3, 2, 1, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1778, 682924, 285627176], [3, 1344, 603288, 271310256], [3, 4, 3, 2, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1722, trivial⟩

theorem t1726 : nodeE 7 [3, 1236, 538632, 248199984] [3, 1344, 603288, 271310256] [2, 4, 2, 1, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1508, 612616, 268323632], [3, 1344, 603288, 271310256], [3, 2, 4, 2, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1725, trivial⟩

theorem t1728 : nodeE 8 [4, 1542, 632268, 276852600] [3, 1344, 603288, 271310256] [2, 3, 4, 2, 1, 0, 2, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1542, 632268, 276852600], [3, 1344, 603288, 271310256], [2, 2, 3, 4, 2, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1727, trivial⟩

theorem t1735 : nodeE 8 [4, 1510, 616724, 271844872] [3, 1344, 603288, 271310256] [3, 3, 2, 3, 1, 0, 2, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1510, 616724, 271844872], [3, 1344, 603288, 271310256], [2, 3, 3, 2, 3, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1734, trivial⟩

theorem t1739 : nodeE 7 [4, 1544, 636376, 280373840] [3, 1344, 603288, 271310256] [4, 2, 3, 1, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1544, 636376, 280373840], [3, 1344, 603288, 271310256], [2, 4, 2, 3, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1738, trivial⟩

end SevenDeck.Order7.Run
