import Order7Split
import Order7Run.M0011
import Order7Run.M0012
import Order7Run.M0094

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t275 : nodeE 7 [2, 924, 426888, 197222256] [2, 886, 400436, 184426216] [2, 2, 1, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([2, 924, 426888, 197222256], [3, 1158, 474420, 204549864], [1, 2, 2, 1, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t274, trivial⟩

theorem t279 : nodeE 7 [2, 924, 426888, 197222256] [4, 1496, 583600, 238210208] [1, 0, 2, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1468, 574856, 237469552], [4, 1496, 583600, 238210208], [4, 1, 0, 2, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t278, trivial⟩

theorem t281 : nodeE 7 [2, 924, 426888, 197222256] [3, 1190, 489964, 209557592] [2, 0, 2, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([2, 924, 426888, 197222256], [3, 1190, 489964, 209557592], [2, 2, 0, 2, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t280, trivial⟩

theorem t284 : nodeE 6 [2, 924, 426888, 197222256] [2, 848, 373000, 169555904] [1, 2, 2, 4, 1, 2] = true :=
  nodeE_split 6 (by decide) [([2, 924, 426888, 197222256], [4, 1460, 560272, 226861136], [0, 1, 2, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t283, trivial⟩

theorem t288 : nodeE 7 [4, 1650, 696924, 299962872] [5, 1950, 778764, 319301592] [3, 0, 0, 3, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1650, 696924, 299962872], [5, 1950, 778764, 319301592], [2, 3, 0, 0, 3, 4, 1, 2])]
    (by decide +kernel) ⟨t287, trivial⟩

theorem t293 : nodeE 6 [3, 1344, 603288, 271310256] [4, 1608, 661800, 279299904] [1, 0, 3, 4, 1, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1344, 603288, 271310256], [6, 2220, 849072, 336605136], [0, 1, 0, 3, 4, 1, 2]), ([3, 1344, 603288, 271310256], [5, 1914, 755436, 307952520], [1, 1, 0, 3, 4, 1, 2])]
    (by decide +kernel) ⟨t291, t292, trivial⟩

theorem t299 : nodeE 6 [4, 1562, 614164, 243049688] [2, 924, 426888, 197222256] [3, 3, 4, 0, 2, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1562, 614164, 243049688], [2, 924, 426888, 197222256], [2, 3, 3, 4, 0, 2, 2])]
    (by decide +kernel) ⟨t298, trivial⟩

theorem t301 : nodeE 6 [5, 1904, 731128, 283051376] [2, 924, 426888, 197222256] [4, 3, 4, 0, 2, 2] = true :=
  nodeE_split 6 (by decide) [([5, 1904, 731128, 283051376], [4, 1536, 614160, 254527488], [0, 4, 3, 4, 0, 2, 2])]
    (by decide +kernel) ⟨t300, trivial⟩

theorem t304 : nodeE 6 [4, 1600, 641600, 257920000] [3, 1266, 543852, 237223944] [1, 4, 4, 0, 2, 2] = true :=
  nodeE_split 6 (by decide) [([5, 1906, 735236, 286572616], [3, 1266, 543852, 237223944], [3, 1, 4, 4, 0, 2, 2])]
    (by decide +kernel) ⟨t303, trivial⟩

theorem t306 : nodeE 7 [4, 1600, 641600, 257920000] [3, 1230, 520524, 225874872] [1, 2, 4, 4, 0, 2, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1600, 641600, 257920000], [4, 1502, 594508, 245998520], [1, 1, 2, 4, 4, 0, 2, 2])]
    (by decide +kernel) ⟨t305, trivial⟩

end SevenDeck.Order7.Run
