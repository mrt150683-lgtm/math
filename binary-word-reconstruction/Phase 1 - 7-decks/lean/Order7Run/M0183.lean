import Order7Split
import Order7Run.M0102
import Order7Run.M0104
import Order7Run.M0157
import Order7Run.M0158
import Order7Run.M0180

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t471 : nodeE 6 [2, 684, 233928, 80003376] [1, 380, 144400, 54872000] [4, 1, 2, 2, 2, 2] = true :=
  nodeE_split 6 (by decide) [([2, 684, 233928, 80003376], [2, 686, 238036, 83524616], [1, 4, 1, 2, 2, 2, 2]), ([2, 684, 233928, 80003376], [1, 380, 144400, 54872000], [2, 4, 1, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t465, t470, trivial⟩

theorem t479 : nodeE 7 [1, 306, 93636, 28652616] [1, 342, 116964, 40001688] [3, 1, 2, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([2, 578, 167620, 48776264], [1, 342, 116964, 40001688], [3, 3, 1, 2, 2, 2, 2, 2]), ([3, 850, 241604, 68899912], [1, 342, 116964, 40001688], [4, 3, 1, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t476, t478, trivial⟩

theorem t487 : nodeE 7 [] [1, 306, 93636, 28652616] [1, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([1, 272, 73984, 20123648], [1, 306, 93636, 28652616], [3, 1, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t486, trivial⟩

theorem t496 : nodeE 9 [] [1, 240, 57600, 13824000] [1, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([2, 420, 88200, 18522000], [1, 240, 57600, 13824000], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t495, trivial⟩

theorem t504 : nodeD [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 1 [94, 51888, 28642176] [] [(false, true, true, false)] = true :=
  nodeD_split [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] rfl 1 (by decide) [([94, 51888, 28642176], [90, 45540, 23043240], [(true, false, false, true), (false, true, true, false)])]
    (by decide +kernel) ⟨t503, trivial⟩

theorem t527 : nodeE 9 [1, 240, 57600, 13824000] [] [3, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([1, 240, 57600, 13824000], [2, 420, 88200, 18522000], [0, 3, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t526, trivial⟩

theorem t538 : nodeE 7 [1, 306, 93636, 28652616] [] [3, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([1, 306, 93636, 28652616], [1, 272, 73984, 20123648], [1, 3, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t537, trivial⟩

theorem t549 : nodeE 7 [1, 342, 116964, 40001688] [1, 306, 93636, 28652616] [1, 3, 2, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([1, 342, 116964, 40001688], [3, 850, 241604, 68899912], [0, 1, 3, 2, 2, 2, 2, 2]), ([1, 342, 116964, 40001688], [2, 578, 167620, 48776264], [1, 1, 3, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t544, t548, trivial⟩

theorem t560 : nodeE 6 [1, 380, 144400, 54872000] [2, 684, 233928, 80003376] [0, 3, 2, 2, 2, 2] = true :=
  nodeE_split 6 (by decide) [([1, 380, 144400, 54872000], [2, 684, 233928, 80003376], [2, 0, 3, 2, 2, 2, 2]), ([2, 686, 238036, 83524616], [2, 684, 233928, 80003376], [3, 0, 3, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t556, t559, trivial⟩

end SevenDeck.Order7.Run
