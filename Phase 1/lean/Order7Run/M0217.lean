import Order7Split
import Order7Run.M0157
import Order7Run.M0214
import Order7Run.M0216

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t534 : nodeE 7 [] [] [2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([], [1, 272, 73984, 20123648], [1, 2, 2, 2, 2, 2, 2, 2]), ([], [], [2, 2, 2, 2, 2, 2, 2, 2]), ([1, 272, 73984, 20123648], [], [3, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t492, t528, t533, trivial⟩

end SevenDeck.Order7.Run
