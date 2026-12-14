import Order7Split
import Order7Run.M0030
import Order7Run.M0031
import Order7Run.M0032
import Order7Run.M0106

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t711 : nodeE 6 [1, 462, 213444, 98611128] [2, 760, 288800, 109744000] [2, 0, 2, 3, 2, 2] = true :=
  nodeE_split 6 (by decide) [([1, 462, 213444, 98611128], [3, 1066, 382436, 138396616], [1, 2, 0, 2, 3, 2, 2])]
    (by decide +kernel) ⟨t710, trivial⟩

theorem t716 : nodeE 7 [3, 1230, 520524, 225874872] [4, 1600, 641600, 257920000] [3, 2, 0, 0, 4, 2, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1502, 594508, 245998520], [4, 1600, 641600, 257920000], [3, 3, 2, 0, 0, 4, 2, 2])]
    (by decide +kernel) ⟨t715, trivial⟩

theorem t720 : nodeE 6 [3, 1266, 543852, 237223944] [4, 1600, 641600, 257920000] [3, 0, 0, 4, 2, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1266, 543852, 237223944], [5, 1906, 735236, 286572616], [1, 3, 0, 0, 4, 2, 2])]
    (by decide +kernel) ⟨t719, trivial⟩

theorem t724 : nodeE 6 [2, 924, 426888, 197222256] [5, 1904, 731128, 283051376] [0, 1, 0, 4, 2, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1536, 614160, 254527488], [5, 1904, 731128, 283051376], [4, 0, 1, 0, 4, 2, 2])]
    (by decide +kernel) ⟨t723, trivial⟩

theorem t726 : nodeE 6 [2, 924, 426888, 197222256] [4, 1562, 614164, 243049688] [1, 1, 0, 4, 2, 2] = true :=
  nodeE_split 6 (by decide) [([2, 924, 426888, 197222256], [4, 1562, 614164, 243049688], [2, 1, 1, 0, 4, 2, 2])]
    (by decide +kernel) ⟨t725, trivial⟩

theorem t733 : nodeE 6 [4, 1608, 661800, 279299904] [3, 1344, 603288, 271310256] [3, 4, 1, 0, 3, 2] = true :=
  nodeE_split 6 (by decide) [([6, 2220, 849072, 336605136], [3, 1344, 603288, 271310256], [4, 3, 4, 1, 0, 3, 2]), ([5, 1914, 755436, 307952520], [3, 1344, 603288, 271310256], [3, 3, 4, 1, 0, 3, 2])]
    (by decide +kernel) ⟨t731, t732, trivial⟩

theorem t735 : nodeE 7 [5, 1950, 778764, 319301592] [4, 1650, 696924, 299962872] [1, 4, 4, 1, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1950, 778764, 319301592], [4, 1650, 696924, 299962872], [2, 1, 4, 4, 1, 0, 3, 2])]
    (by decide +kernel) ⟨t734, trivial⟩

theorem t741 : nodeE 6 [2, 848, 373000, 169555904] [2, 924, 426888, 197222256] [3, 2, 2, 0, 3, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1460, 560272, 226861136], [2, 924, 426888, 197222256], [4, 3, 2, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t740, trivial⟩

theorem t743 : nodeE 7 [3, 1190, 489964, 209557592] [2, 924, 426888, 197222256] [2, 4, 2, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1190, 489964, 209557592], [2, 924, 426888, 197222256], [2, 2, 4, 2, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t742, trivial⟩

theorem t745 : nodeE 7 [4, 1496, 583600, 238210208] [2, 924, 426888, 197222256] [3, 4, 2, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1496, 583600, 238210208], [4, 1468, 574856, 237469552], [0, 3, 4, 2, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t744, trivial⟩

end SevenDeck.Order7.Run
