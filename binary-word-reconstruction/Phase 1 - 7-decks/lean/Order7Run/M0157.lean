import Order7Split
import Order7Run.M0020
import Order7Run.M0102
import Order7Run.M0103
import Order7Run.M0104
import Order7Run.M0154

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t457 : nodeE 8 [2, 648, 210600, 68654304] [1, 380, 144400, 54872000] [2, 3, 3, 1, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 648, 210600, 68654304], [1, 380, 144400, 54872000], [2, 2, 3, 3, 1, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t456, trivial⟩

theorem t465 : nodeE 7 [2, 684, 233928, 80003376] [2, 686, 238036, 83524616] [1, 4, 1, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([2, 684, 233928, 80003376], [2, 686, 238036, 83524616], [2, 1, 4, 1, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t464, trivial⟩

theorem t470 : nodeE 7 [2, 684, 233928, 80003376] [1, 380, 144400, 54872000] [2, 4, 1, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([2, 684, 233928, 80003376], [3, 924, 292368, 95119296], [0, 2, 4, 1, 2, 2, 2, 2]), ([2, 684, 233928, 80003376], [2, 652, 218384, 74995648], [1, 2, 4, 1, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t467, t469, trivial⟩

theorem t476 : nodeE 8 [2, 578, 167620, 48776264] [1, 342, 116964, 40001688] [3, 3, 1, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 578, 167620, 48776264], [1, 342, 116964, 40001688], [2, 3, 3, 1, 2, 2, 2, 2, 2]), ([3, 818, 225220, 62600264], [1, 342, 116964, 40001688], [3, 3, 3, 1, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t474, t475, trivial⟩

theorem t482 : nodeE 7 [2, 612, 187272, 57305232] [1, 342, 116964, 40001688] [4, 1, 2, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([2, 612, 187272, 57305232], [1, 342, 116964, 40001688], [2, 4, 1, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t481, trivial⟩

theorem t486 : nodeE 8 [1, 272, 73984, 20123648] [1, 306, 93636, 28652616] [3, 1, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 512, 131584, 33947648], [1, 306, 93636, 28652616], [3, 3, 1, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t485, trivial⟩

theorem t492 : nodeE 8 [] [1, 272, 73984, 20123648] [1, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([1, 240, 57600, 13824000], [1, 272, 73984, 20123648], [3, 1, 2, 2, 2, 2, 2, 2, 2]), ([2, 480, 115200, 27648000], [1, 272, 73984, 20123648], [4, 1, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t489, t491, trivial⟩

theorem t495 : nodeE 10 [2, 420, 88200, 18522000] [1, 240, 57600, 13824000] [4, 1, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 10 (by decide) [([2, 420, 88200, 18522000], [1, 240, 57600, 13824000], [2, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t494, trivial⟩

theorem t503 : nodeD [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 2 [94, 51888, 28642176] [90, 45540, 23043240] [(true, false, false, true), (false, true, true, false)] = true :=
  nodeD_split [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] rfl 2 (by decide) [([94, 51888, 28642176], [90, 45540, 23043240], [(false, false, false, false), (true, false, false, true), (false, true, true, false)]), ([94, 51888, 28642176], [176, 85272, 41399424], [(true, false, false, true), (true, false, false, true), (false, true, true, false)])]
    (by decide +kernel) ⟨t500, t502, trivial⟩

theorem t526 : nodeE 10 [1, 240, 57600, 13824000] [2, 420, 88200, 18522000] [0, 3, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 10 (by decide) [([1, 240, 57600, 13824000], [2, 420, 88200, 18522000], [2, 0, 3, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t525, trivial⟩

theorem t533 : nodeE 8 [1, 272, 73984, 20123648] [] [3, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([1, 272, 73984, 20123648], [2, 480, 115200, 27648000], [0, 3, 2, 2, 2, 2, 2, 2, 2]), ([1, 272, 73984, 20123648], [1, 240, 57600, 13824000], [1, 3, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t530, t532, trivial⟩

theorem t537 : nodeE 8 [1, 306, 93636, 28652616] [1, 272, 73984, 20123648] [1, 3, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([1, 306, 93636, 28652616], [2, 512, 131584, 33947648], [1, 1, 3, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t536, trivial⟩

theorem t542 : nodeE 7 [1, 342, 116964, 40001688] [2, 612, 187272, 57305232] [0, 3, 2, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([1, 342, 116964, 40001688], [2, 612, 187272, 57305232], [2, 0, 3, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t541, trivial⟩

end SevenDeck.Order7.Run
