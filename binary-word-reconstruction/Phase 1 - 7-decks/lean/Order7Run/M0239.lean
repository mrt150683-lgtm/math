import Order7Comp
import Order7Run.M0236

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row84 : leafC [false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row85 : leafC [false, true, false, true, true, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, true, true, false, true, false, false, false, true, false, true]
    [true, false, true, false, false, false, true, false, true, true, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false] = true := by decide +kernel

theorem row86 : leafC [false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, true, false, false, true, false, false, false, false, false, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, true, false, false, true, true, true, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false] = true := by decide +kernel

theorem row87 : leafC [false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false] = true := by decide +kernel

theorem row88 : leafC [false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false] = true := by decide +kernel

theorem row89 : leafC [false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
