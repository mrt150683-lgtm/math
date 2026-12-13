import Order7Split
import Order7Run.M0183
import Order7Run.M0213
import Order7Run.M0215

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t528 : nodeE 8 [] [] [2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([], [1, 240, 57600, 13824000], [1, 2, 2, 2, 2, 2, 2, 2, 2]), ([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2]), ([1, 240, 57600, 13824000], [], [3, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t496, t523, t527, trivial⟩

end SevenDeck.Order7.Run
