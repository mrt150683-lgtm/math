import Order7Split
import Order7Run.M0075
import Order7Run.M0076
import Order7Run.M0139

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1742 : nodeE 7 [3, 1274, 566068, 263070296] [4, 1650, 696924, 299962872] [1, 3, 3, 1, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1546, 640052, 283193944], [4, 1650, 696924, 299962872], [3, 1, 3, 3, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1741, trivial⟩

theorem t1744 : nodeE 8 [3, 1274, 566068, 263070296] [3, 1344, 603288, 271310256] [2, 2, 3, 3, 1, 0, 2, 3] = true :=
  nodeE_split 8 (by decide) [([3, 1274, 566068, 263070296], [3, 1344, 603288, 271310256], [2, 2, 2, 3, 3, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1743, trivial⟩

theorem t1748 : nodeE 6 [4, 1616, 683032, 303071984] [3, 1344, 603288, 271310256] [4, 3, 1, 0, 2, 3] = true :=
  nodeE_split 6 (by decide) [([4, 1616, 683032, 303071984], [5, 1956, 790560, 328615488], [0, 4, 3, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1747, trivial⟩

theorem t1751 : nodeE 7 [5, 1924, 780776, 335245840] [5, 2028, 837216, 351313632] [4, 0, 4, 1, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1924, 780776, 335245840], [5, 2028, 837216, 351313632], [2, 4, 0, 4, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1750, trivial⟩

theorem t1754 : nodeE 7 [3, 1312, 593504, 277940608] [4, 1686, 720252, 311311944] [2, 1, 4, 1, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1584, 667488, 298064256], [4, 1686, 720252, 311311944], [3, 2, 1, 4, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1753, trivial⟩

theorem t1758 : nodeE 6 [3, 1312, 593504, 277940608] [3, 1344, 603288, 271310256] [2, 4, 1, 0, 2, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1312, 593504, 277940608], [5, 1956, 790560, 328615488], [0, 2, 4, 1, 0, 2, 3])]
    (by decide +kernel) ⟨t1757, trivial⟩

theorem t1762 : nodeE 7 [5, 1848, 725904, 305505216] [4, 1684, 715688, 306966256] [4, 4, 0, 2, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1848, 725904, 305505216], [4, 1684, 715688, 306966256], [2, 4, 4, 0, 2, 0, 2, 3])]
    (by decide +kernel) ⟨t1761, trivial⟩

theorem t1766 : nodeE 7 [3, 1164, 491976, 225501840] [3, 1304, 571288, 252094256] [4, 2, 1, 2, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1436, 565960, 245625488], [3, 1304, 571288, 252094256], [3, 4, 2, 1, 2, 0, 2, 3])]
    (by decide +kernel) ⟨t1765, trivial⟩

theorem t1769 : nodeE 7 [2, 894, 421668, 208198296] [3, 1304, 571288, 252094256] [2, 3, 1, 2, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1438, 569636, 248445592], [3, 1304, 571288, 252094256], [4, 2, 3, 1, 2, 0, 2, 3])]
    (by decide +kernel) ⟨t1768, trivial⟩

theorem t1771 : nodeE 8 [3, 1200, 515304, 236850912] [3, 1304, 571288, 252094256] [2, 3, 3, 1, 2, 0, 2, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1440, 572904, 250674912], [3, 1304, 571288, 252094256], [3, 2, 3, 3, 1, 2, 0, 2, 3])]
    (by decide +kernel) ⟨t1770, trivial⟩

end SevenDeck.Order7.Run
