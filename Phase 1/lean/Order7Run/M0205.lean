import Order7Split
import Order7Run.M0200
import Order7Run.M0201
import Order7Run.M0202
import Order7Run.M0203
import Order7Run.M0204

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t511 : nodeE 19 [] [] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 19 (by decide) [([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t510, trivial⟩

theorem t1709 : nodeE 2 [1, 552, 304704, 168196608] [1, 506, 256036, 129554216] [1, 3] = true :=
  nodeE_split 2 (by decide) [([1, 552, 304704, 168196608], [3, 1430, 682924, 326776472], [0, 1, 3]), ([1, 552, 304704, 168196608], [2, 968, 469480, 228165344], [1, 1, 3]), ([1, 552, 304704, 168196608], [1, 506, 256036, 129554216], [2, 1, 3]), ([2, 1014, 518148, 266807736], [1, 506, 256036, 129554216], [3, 1, 3])]
    (by decide +kernel) ⟨t1423, t1585, t1691, t1708, trivial⟩

end SevenDeck.Order7.Run
