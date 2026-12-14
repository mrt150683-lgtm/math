import Order7Split
import Order7Run.M0197
import Order7Run.M0203
import Order7Run.M0204
import Order7Run.M0205

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t512 : nodeE 18 [] [] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 18 (by decide) [([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t511, trivial⟩

theorem t1843 : nodeE 1 [1, 552, 304704, 168196608] [] [3] = true :=
  nodeE_split 1 (by decide) [([1, 552, 304704, 168196608], [2, 1012, 512072, 259108432], [0, 3]), ([1, 552, 304704, 168196608], [1, 506, 256036, 129554216], [1, 3]), ([1, 552, 304704, 168196608], [], [2, 3]), ([2, 1058, 560740, 297750824], [], [3, 3])]
    (by decide +kernel) ⟨t1343, t1709, t1836, t1842, trivial⟩

end SevenDeck.Order7.Run
