import Order7Comp
import Order7Run.M0290

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row408 : leafC [false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true]
    [false, false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row409 : leafC [false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true]
    [false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row410 : leafC [false, false, false, true, true, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true]
    [false, false, true, false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row411 : leafC [false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true]
    [false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row412 : leafC [false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, true]
    [false, false, false, false, false, true, false, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row413 : leafC [false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, true]
    [false, false, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
