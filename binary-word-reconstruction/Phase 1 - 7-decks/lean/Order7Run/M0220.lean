import Order7Split
import Order7Run.M0023
import Order7Run.M0199
import Order7Run.M0217
import Order7Run.M0219

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t571 : nodeE 4 [] [] [2, 2, 2, 2] = true :=
  nodeE_split 4 (by decide) [([], [1, 380, 144400, 54872000], [1, 2, 2, 2, 2]), ([], [], [2, 2, 2, 2, 2]), ([1, 380, 144400, 54872000], [], [3, 2, 2, 2, 2]), ([2, 760, 288800, 109744000], [], [4, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t472, t551, t569, t570, trivial⟩

end SevenDeck.Order7.Run
