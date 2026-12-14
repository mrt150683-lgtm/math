import Order7Comp
import Order7Run.M0243

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row126 : leafC [false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, true, true, true, true, false, false, true, true, false, false, false, false, true, true, false, true, false, false, false, false, true, false, false, true, true, false, true, false, false, true]
    [true, false, false, true, false, true, true, false, false, true, false, false, false, false, true, false, true, true, false, false, false, false, true, true, false, false, true, true, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row127 : leafC [false, true, true, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, false, true, false, false, true]
    [true, false, false, true, false, true, false, true, false, false, false, false, true, true, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true, true, false, true, false, false, false, false, true, false, true, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row128 : leafC [false, true, true, false, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, true, false, true, false, true, true, false, false, true, false, false, true, false, true, false, false, true]
    [true, false, false, true, false, true, false, false, true, false, false, true, true, false, true, false, true, false, false, true, false, true, false, false, false, false, false, true, false, true, true, false, true, false, true, false, false, true, true, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row129 : leafC [false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, true]
    [true, false, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row130 : leafC [false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, true]
    [true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row131 : leafC [false, true, true, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true]
    [true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
