import Order7Split
import Order7Run.M0182
import Order7Run.M0184
import Order7Run.M0202
import Order7Run.M0218
import Order7Run.M0220

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t620 : nodeE 3 [] [] [2, 2, 2] = true :=
  nodeE_split 3 (by decide) [([], [2, 840, 352800, 148176000], [0, 2, 2, 2]), ([], [1, 420, 176400, 74088000], [1, 2, 2, 2]), ([], [], [2, 2, 2, 2]), ([1, 420, 176400, 74088000], [], [3, 2, 2, 2]), ([2, 840, 352800, 148176000], [], [4, 2, 2, 2])]
    (by decide +kernel) ⟨t410, t454, t571, t615, t619, trivial⟩

end SevenDeck.Order7.Run
