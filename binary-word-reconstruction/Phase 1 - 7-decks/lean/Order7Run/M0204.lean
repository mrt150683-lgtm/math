import Order7Split
import Order7Run.M0197
import Order7Run.M0201
import Order7Run.M0203

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t510 : nodeE 20 [] [] [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 20 (by decide) [([], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t509, trivial⟩

theorem t1585 : nodeE 3 [1, 552, 304704, 168196608] [2, 968, 469480, 228165344] [1, 1, 3] = true :=
  nodeE_split 3 (by decide) [([1, 552, 304704, 168196608], [3, 1388, 645880, 302253344], [1, 1, 1, 3]), ([1, 552, 304704, 168196608], [2, 968, 469480, 228165344], [2, 1, 1, 3]), ([2, 972, 481104, 242284608], [2, 968, 469480, 228165344], [3, 1, 1, 3]), ([3, 1392, 657504, 316372608], [2, 968, 469480, 228165344], [4, 1, 1, 3])]
    (by decide +kernel) ⟨t1449, t1525, t1573, t1584, trivial⟩

theorem t1836 : nodeE 2 [1, 552, 304704, 168196608] [] [2, 3] = true :=
  nodeE_split 2 (by decide) [([1, 552, 304704, 168196608], [2, 924, 426888, 197222256], [0, 2, 3]), ([1, 552, 304704, 168196608], [1, 462, 213444, 98611128], [1, 2, 3])]
    (by decide +kernel) ⟨t1803, t1835, trivial⟩

end SevenDeck.Order7.Run
