import Order7Split
import Order7Run.M0194
import Order7Run.M0216
import Order7Run.M0218

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t551 : nodeE 5 [] [] [2, 2, 2, 2, 2] = true :=
  nodeE_split 5 (by decide) [([], [1, 342, 116964, 40001688], [1, 2, 2, 2, 2, 2]), ([], [], [2, 2, 2, 2, 2, 2]), ([1, 342, 116964, 40001688], [], [3, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t483, t539, t550, trivial⟩

end SevenDeck.Order7.Run
