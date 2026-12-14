import Order7Split
import Order7Run.M0036
import Order7Run.M0037
import Order7Run.M0111

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t854 : nodeE 7 [3, 1266, 544836, 239298216] [3, 1302, 566244, 246787128] [2, 2, 4, 0, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1538, 618820, 259421864], [3, 1302, 566244, 246787128], [3, 2, 2, 4, 0, 1, 3, 2])]
    (by decide +kernel) ⟨t853, trivial⟩

theorem t856 : nodeE 7 [4, 1572, 638472, 267950832] [3, 1302, 566244, 246787128] [3, 2, 4, 0, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1572, 638472, 267950832], [4, 1574, 640228, 266910776], [1, 3, 2, 4, 0, 1, 3, 2])]
    (by decide +kernel) ⟨t855, trivial⟩

theorem t859 : nodeE 7 [4, 1608, 661800, 279299904] [5, 1914, 753516, 304092360] [0, 3, 4, 0, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1880, 735784, 299423552], [5, 1914, 753516, 304092360], [3, 0, 3, 4, 0, 1, 3, 2])]
    (by decide +kernel) ⟨t858, trivial⟩

theorem t861 : nodeE 7 [4, 1608, 661800, 279299904] [4, 1608, 659880, 275439744] [1, 3, 4, 0, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1608, 661800, 279299904], [5, 1880, 733864, 295563392], [1, 1, 3, 4, 0, 1, 3, 2])]
    (by decide +kernel) ⟨t860, trivial⟩

theorem t866 : nodeE 7 [4, 1496, 583600, 238210208] [3, 1262, 534244, 227571128] [3, 4, 1, 1, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1496, 583600, 238210208], [4, 1534, 608228, 247694776], [1, 3, 4, 1, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t865, trivial⟩

theorem t871 : nodeE 8 [3, 1084, 423656, 178330480] [2, 882, 389844, 172699128] [3, 3, 2, 2, 1, 1, 3, 2] = true :=
  nodeE_split 8 (by decide) [([3, 1084, 423656, 178330480], [2, 882, 389844, 172699128], [2, 3, 3, 2, 2, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t870, trivial⟩

theorem t875 : nodeE 7 [3, 1118, 443308, 186859448] [2, 882, 389844, 172699128] [4, 2, 2, 1, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1118, 443308, 186859448], [3, 1154, 463828, 192822776], [1, 4, 2, 2, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t874, trivial⟩

theorem t878 : nodeE 7 [2, 848, 373000, 169555904] [3, 1188, 483480, 201351744] [1, 3, 2, 1, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1120, 446984, 189679552], [3, 1188, 483480, 201351744], [3, 1, 3, 2, 1, 1, 3, 2])]
    (by decide +kernel) ⟨t877, trivial⟩

end SevenDeck.Order7.Run
