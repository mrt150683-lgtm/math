import Order7Split
import Order7Run.M0022
import Order7Run.M0023
import Order7Run.M0101

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t536 : nodeE 9 [1, 306, 93636, 28652616] [2, 512, 131584, 33947648] [1, 1, 3, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([1, 306, 93636, 28652616], [3, 722, 175684, 43208648], [1, 1, 1, 3, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t535, trivial⟩

theorem t541 : nodeE 8 [1, 342, 116964, 40001688] [2, 612, 187272, 57305232] [2, 0, 3, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 582, 174564, 53825688], [2, 612, 187272, 57305232], [3, 2, 0, 3, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t540, trivial⟩

theorem t544 : nodeE 8 [1, 342, 116964, 40001688] [3, 850, 241604, 68899912] [0, 1, 3, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 582, 174564, 53825688], [3, 850, 241604, 68899912], [3, 0, 1, 3, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t543, trivial⟩

theorem t546 : nodeE 9 [1, 342, 116964, 40001688] [2, 578, 167620, 48776264] [2, 1, 1, 3, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([1, 342, 116964, 40001688], [2, 578, 167620, 48776264], [2, 2, 1, 1, 3, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t545, trivial⟩

theorem t553 : nodeE 8 [2, 652, 218384, 74995648] [2, 684, 233928, 80003376] [3, 2, 0, 3, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 652, 218384, 74995648], [2, 684, 233928, 80003376], [2, 3, 2, 0, 3, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t552, trivial⟩

theorem t555 : nodeE 8 [3, 924, 292368, 95119296] [2, 684, 233928, 80003376] [4, 2, 0, 3, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 924, 292368, 95119296], [4, 1164, 349128, 107651376], [0, 4, 2, 0, 3, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t554, trivial⟩

theorem t558 : nodeE 8 [2, 686, 238036, 83524616] [2, 684, 233928, 80003376] [2, 3, 0, 3, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 686, 238036, 83524616], [3, 924, 291528, 93827376], [1, 2, 3, 0, 3, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t557, trivial⟩

theorem t562 : nodeE 7 [1, 380, 144400, 54872000] [3, 954, 304236, 97306920] [0, 1, 3, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([2, 652, 218384, 74995648], [3, 954, 304236, 97306920], [3, 0, 1, 3, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t561, trivial⟩

theorem t564 : nodeE 9 [1, 380, 144400, 54872000] [2, 648, 210600, 68654304] [2, 2, 1, 1, 3, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([2, 590, 188500, 64133000], [2, 648, 210600, 68654304], [3, 2, 2, 1, 1, 3, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t563, trivial⟩

theorem t573 : nodeE 8 [2, 726, 270036, 102740616] [2, 760, 288800, 109744000] [2, 3, 2, 0, 3, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 966, 327636, 116564616], [2, 760, 288800, 109744000], [3, 2, 3, 2, 0, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t572, trivial⟩

end SevenDeck.Order7.Run
