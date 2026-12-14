import Order7Split
import Order7Run.M0203
import Order7Run.M0206
import Order7Run.M0221
import Order7Run.M0223

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t2022 : nodeE 0 [] [] [] = true :=
  nodeE_split 0 (by decide) [([], [], [2]), ([1, 552, 304704, 168196608], [], [3]), ([2, 1104, 609408, 336393216], [], [4])]
    (by decide +kernel) ⟨t1029, t1843, t2021, trivial⟩

end SevenDeck.Order7.Run
