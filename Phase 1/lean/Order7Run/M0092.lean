import Order7Split
import Order7Run.M0005
import Order7Run.M0006
import Order7Run.M0007
import Order7Run.M0089

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t141 : nodeE 8 [2, 882, 389844, 172699128] [2, 848, 373000, 169555904] [2, 2, 1, 2, 3, 3, 1, 2] = true :=
  nodeE_split 8 (by decide) [([2, 882, 389844, 172699128], [2, 848, 373000, 169555904], [2, 2, 2, 1, 2, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t140, trivial⟩

theorem t143 : nodeE 8 [3, 1154, 463828, 192822776] [2, 848, 373000, 169555904] [3, 2, 1, 2, 3, 3, 1, 2] = true :=
  nodeE_split 8 (by decide) [([3, 1154, 463828, 192822776], [4, 1328, 488200, 197203904], [0, 3, 2, 1, 2, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t142, trivial⟩

theorem t146 : nodeE 7 [3, 1188, 483480, 201351744] [2, 848, 373000, 169555904] [3, 1, 2, 3, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1188, 483480, 201351744], [3, 1120, 446984, 189679552], [1, 3, 1, 2, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t145, trivial⟩

theorem t149 : nodeE 7 [2, 882, 389844, 172699128] [3, 1118, 443308, 186859448] [0, 2, 2, 3, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1154, 463828, 192822776], [3, 1118, 443308, 186859448], [3, 0, 2, 2, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t148, trivial⟩

theorem t151 : nodeE 8 [2, 882, 389844, 172699128] [3, 1084, 423656, 178330480] [1, 1, 2, 2, 3, 3, 1, 2] = true :=
  nodeE_split 8 (by decide) [([2, 882, 389844, 172699128], [3, 1084, 423656, 178330480], [2, 1, 1, 2, 2, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t150, trivial⟩

theorem t157 : nodeE 7 [3, 1262, 534244, 227571128] [4, 1496, 583600, 238210208] [1, 0, 3, 3, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1534, 608228, 247694776], [4, 1496, 583600, 238210208], [3, 1, 0, 3, 3, 3, 1, 2])]
    (by decide +kernel) ⟨t156, trivial⟩

theorem t163 : nodeE 7 [4, 1608, 659880, 275439744] [4, 1608, 661800, 279299904] [3, 1, 0, 4, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1880, 733864, 295563392], [4, 1608, 661800, 279299904], [3, 3, 1, 0, 4, 3, 1, 2])]
    (by decide +kernel) ⟨t162, trivial⟩

theorem t165 : nodeE 7 [5, 1914, 753516, 304092360] [4, 1608, 661800, 279299904] [4, 1, 0, 4, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1914, 753516, 304092360], [5, 1880, 735784, 299423552], [1, 4, 1, 0, 4, 3, 1, 2])]
    (by decide +kernel) ⟨t164, trivial⟩

theorem t168 : nodeE 7 [3, 1302, 566244, 246787128] [4, 1572, 638472, 267950832] [1, 2, 0, 4, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1574, 640228, 266910776], [4, 1572, 638472, 267950832], [3, 1, 2, 0, 4, 3, 1, 2])]
    (by decide +kernel) ⟨t167, trivial⟩

end SevenDeck.Order7.Run
