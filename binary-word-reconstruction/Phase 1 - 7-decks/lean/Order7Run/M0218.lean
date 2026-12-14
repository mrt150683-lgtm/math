import Order7Split
import Order7Run.M0183
import Order7Run.M0215
import Order7Run.M0217

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t539 : nodeE 6 [] [] [2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 6 (by decide) [([], [1, 306, 93636, 28652616], [1, 2, 2, 2, 2, 2, 2]), ([], [], [2, 2, 2, 2, 2, 2, 2]), ([1, 306, 93636, 28652616], [], [3, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t487, t534, t538, trivial⟩

end SevenDeck.Order7.Run
