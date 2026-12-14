import Order7Comp
import Order7Run.M0240

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row108 : leafC [false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row109 : leafC [false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row110 : leafC [false, true, false, true, false, false, false, false, false, true, true, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row111 : leafC [false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row112 : leafC [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row113 : leafC [false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
