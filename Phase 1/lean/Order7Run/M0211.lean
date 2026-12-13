import Order7Split
import Order7Run.M0208
import Order7Run.M0210

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t517 : nodeE 13 [] [] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 13 (by decide) [([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t516, trivial⟩

end SevenDeck.Order7.Run
