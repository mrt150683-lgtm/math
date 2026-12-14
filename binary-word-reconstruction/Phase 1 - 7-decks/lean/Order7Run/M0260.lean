import Order7Comp
import Order7Run.M0257

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row210 : leafC [false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false, true]
    [true, false, false, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row211 : leafC [false, true, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, true]
    [true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row212 : leafC [false, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row213 : leafC [false, true, true, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true]
    [true, false, false, true, false, true, false, true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row214 : leafC [false, true, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row215 : leafC [false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, true, true, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
