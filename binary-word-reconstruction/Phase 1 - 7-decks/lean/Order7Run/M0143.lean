import Order7Split
import Order7Run.M0077
import Order7Run.M0078
import Order7Run.M0140

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1777 : nodeE 6 [3, 1236, 538632, 248199984] [3, 1304, 571288, 252094256] [4, 1, 2, 0, 2, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1236, 538632, 248199984], [3, 1304, 571288, 252094256], [2, 4, 1, 2, 0, 2, 3]), ([3, 1236, 538632, 248199984], [4, 1610, 664924, 280746872], [1, 4, 1, 2, 0, 2, 3])]
    (by decide +kernel) ⟨t1775, t1776, trivial⟩

theorem t1780 : nodeE 8 [3, 1130, 472324, 216972872] [3, 1266, 543852, 237223944] [3, 3, 1, 2, 2, 0, 2, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1370, 529924, 230796872], [3, 1266, 543852, 237223944], [3, 3, 3, 1, 2, 2, 0, 2, 3])]
    (by decide +kernel) ⟨t1779, trivial⟩

theorem t1783 : nodeE 7 [3, 1164, 491976, 225501840] [3, 1266, 543852, 237223944] [4, 1, 2, 2, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1164, 491976, 225501840], [3, 1266, 543852, 237223944], [2, 4, 1, 2, 2, 0, 2, 3])]
    (by decide +kernel) ⟨t1782, trivial⟩

theorem t1786 : nodeE 10 [3, 1002, 406404, 191281608] [2, 924, 426888, 197222256] [3, 3, 2, 2, 2, 2, 2, 0, 2, 3] = true :=
  nodeE_split 10 (by decide) [([4, 1184, 439528, 197310176], [2, 924, 426888, 197222256], [3, 3, 3, 2, 2, 2, 2, 2, 0, 2, 3])]
    (by decide +kernel) ⟨t1785, trivial⟩

theorem t1794 : nodeE 5 [2, 932, 449104, 223068608] [2, 924, 426888, 197222256] [3, 2, 0, 2, 3] = true :=
  nodeE_split 5 (by decide) [([2, 932, 449104, 223068608], [4, 1608, 660816, 277225632], [0, 3, 2, 0, 2, 3])]
    (by decide +kernel) ⟨t1793, trivial⟩

theorem t1797 : nodeE 6 [2, 972, 481104, 242284608] [4, 1684, 715688, 306966256] [2, 0, 3, 0, 2, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1278, 574740, 270937224], [4, 1684, 715688, 306966256], [3, 2, 0, 3, 0, 2, 3])]
    (by decide +kernel) ⟨t1796, trivial⟩

theorem t1801 : nodeE 5 [2, 972, 481104, 242284608] [3, 1304, 571288, 252094256] [1, 3, 0, 2, 3] = true :=
  nodeE_split 5 (by decide) [([2, 972, 481104, 242284608], [5, 1988, 805216, 332097632], [0, 1, 3, 0, 2, 3])]
    (by decide +kernel) ⟨t1800, trivial⟩

theorem t1805 : nodeE 7 [4, 1542, 632268, 276852600] [4, 1682, 710644, 301659128] [3, 4, 1, 0, 1, 2, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1814, 706252, 296976248], [4, 1682, 710644, 301659128], [3, 3, 4, 1, 0, 1, 2, 3])]
    (by decide +kernel) ⟨t1804, trivial⟩

theorem t1807 : nodeE 7 [5, 1848, 725904, 305505216] [4, 1682, 710644, 301659128] [4, 4, 1, 0, 1, 2, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1848, 725904, 305505216], [5, 1954, 784628, 321782776], [1, 4, 4, 1, 0, 1, 2, 3])]
    (by decide +kernel) ⟨t1806, trivial⟩

theorem t1811 : nodeE 8 [4, 1402, 546308, 237096520] [3, 1302, 566244, 246787128] [4, 3, 2, 2, 0, 1, 2, 3] = true :=
  nodeE_split 8 (by decide) [([5, 1642, 603908, 250920520], [3, 1302, 566244, 246787128], [3, 4, 3, 2, 2, 0, 1, 2, 3])]
    (by decide +kernel) ⟨t1810, trivial⟩

theorem t1814 : nodeE 7 [3, 1164, 491976, 225501840] [3, 1302, 566244, 246787128] [4, 2, 2, 0, 1, 2, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1436, 565960, 245625488], [3, 1302, 566244, 246787128], [3, 4, 2, 2, 0, 1, 2, 3])]
    (by decide +kernel) ⟨t1813, trivial⟩

end SevenDeck.Order7.Run
