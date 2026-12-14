import Order7Split
import Order7Run.M0211
import Order7Run.M0213

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t520 : nodeE 10 [] [] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 10 (by decide) [([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t519, trivial⟩

end SevenDeck.Order7.Run
