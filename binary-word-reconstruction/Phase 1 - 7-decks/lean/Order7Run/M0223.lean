import Order7Split
import Order7Run.M0201
import Order7Run.M0202
import Order7Run.M0220
import Order7Run.M0222

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1029 : nodeE 1 [] [] [2] = true :=
  nodeE_split 1 (by decide) [([], [2, 1012, 512072, 259108432], [0, 2]), ([], [1, 506, 256036, 129554216], [1, 2]), ([], [], [2, 2]), ([1, 506, 256036, 129554216], [], [3, 2]), ([2, 1012, 512072, 259108432], [], [4, 2])]
    (by decide +kernel) ⟨t52, t297, t730, t975, t1028, trivial⟩

end SevenDeck.Order7.Run
