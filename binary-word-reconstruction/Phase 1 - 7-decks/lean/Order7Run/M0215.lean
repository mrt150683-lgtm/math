import Order7Split
import Order7Run.M0103
import Order7Run.M0212
import Order7Run.M0214

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t523 : nodeE 9 [] [] [2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([], [1, 210, 44100, 9261000], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2]), ([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]), ([1, 210, 44100, 9261000], [], [3, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t498, t520, t522, trivial⟩

end SevenDeck.Order7.Run
