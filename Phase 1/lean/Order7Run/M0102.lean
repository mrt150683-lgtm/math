import Order7Split
import Order7Run.M0019
import Order7Run.M0020
import Order7Run.M0099

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t448 : nodeE 8 [2, 760, 288800, 109744000] [3, 998, 344020, 122864264] [1, 1, 2, 4, 1, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 760, 288800, 109744000], [3, 998, 344020, 122864264], [2, 1, 1, 2, 4, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t447, trivial⟩

theorem t450 : nodeE 8 [2, 760, 288800, 109744000] [2, 726, 270036, 102740616] [2, 1, 2, 4, 1, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 760, 288800, 109744000], [3, 966, 327636, 116564616], [1, 2, 1, 2, 4, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t449, trivial⟩

theorem t456 : nodeE 9 [2, 648, 210600, 68654304] [1, 380, 144400, 54872000] [2, 2, 3, 3, 1, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([2, 648, 210600, 68654304], [2, 590, 188500, 64133000], [1, 2, 2, 3, 3, 1, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t455, trivial⟩

theorem t460 : nodeE 7 [3, 954, 304236, 97306920] [1, 380, 144400, 54872000] [4, 3, 1, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 954, 304236, 97306920], [2, 652, 218384, 74995648], [1, 4, 3, 1, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t459, trivial⟩

theorem t464 : nodeE 8 [2, 684, 233928, 80003376] [2, 686, 238036, 83524616] [2, 1, 4, 1, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 924, 291528, 93827376], [2, 686, 238036, 83524616], [3, 2, 1, 4, 1, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t463, trivial⟩

theorem t467 : nodeE 8 [2, 684, 233928, 80003376] [3, 924, 292368, 95119296] [0, 2, 4, 1, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([4, 1164, 349128, 107651376], [3, 924, 292368, 95119296], [4, 0, 2, 4, 1, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t466, trivial⟩

theorem t469 : nodeE 8 [2, 684, 233928, 80003376] [2, 652, 218384, 74995648] [1, 2, 4, 1, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 684, 233928, 80003376], [2, 652, 218384, 74995648], [2, 1, 2, 4, 1, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t468, trivial⟩

theorem t474 : nodeE 9 [2, 578, 167620, 48776264] [1, 342, 116964, 40001688] [2, 3, 3, 1, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([2, 578, 167620, 48776264], [1, 342, 116964, 40001688], [2, 2, 3, 3, 1, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t473, trivial⟩

theorem t478 : nodeE 8 [3, 850, 241604, 68899912] [1, 342, 116964, 40001688] [4, 3, 1, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 850, 241604, 68899912], [2, 582, 174564, 53825688], [1, 4, 3, 1, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t477, trivial⟩

theorem t481 : nodeE 8 [2, 612, 187272, 57305232] [1, 342, 116964, 40001688] [2, 4, 1, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 612, 187272, 57305232], [2, 582, 174564, 53825688], [1, 2, 4, 1, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t480, trivial⟩

end SevenDeck.Order7.Run
