import Order7Split
import Order7Run.M0199
import Order7Run.M0203
import Order7Run.M0219
import Order7Run.M0221

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t730 : nodeE 2 [] [] [2, 2] = true :=
  nodeE_split 2 (by decide) [([], [2, 924, 426888, 197222256], [0, 2, 2]), ([], [1, 462, 213444, 98611128], [1, 2, 2]), ([], [], [2, 2, 2]), ([1, 462, 213444, 98611128], [], [3, 2, 2]), ([2, 924, 426888, 197222256], [], [4, 2, 2])]
    (by decide +kernel) ⟨t312, t406, t620, t714, t729, trivial⟩

end SevenDeck.Order7.Run
