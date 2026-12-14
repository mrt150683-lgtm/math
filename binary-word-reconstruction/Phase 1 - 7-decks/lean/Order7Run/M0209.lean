import Order7Split
import Order7Run.M0206
import Order7Run.M0208

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t515 : nodeE 15 [] [] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 15 (by decide) [([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t514, trivial⟩

end SevenDeck.Order7.Run
