import Order7Split
import Order7Run.M0209
import Order7Run.M0211

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t518 : nodeE 12 [] [] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 12 (by decide) [([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t517, trivial⟩

end SevenDeck.Order7.Run
