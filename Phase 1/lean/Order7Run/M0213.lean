import Order7Split
import Order7Run.M0210
import Order7Run.M0212

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t519 : nodeE 11 [] [] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 11 (by decide) [([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t518, trivial⟩

end SevenDeck.Order7.Run
