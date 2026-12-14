import Order7Comp
import Order7Run.M0248

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row156 : leafC [false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false] = true := by decide +kernel

theorem row157 : leafC [false, true, true, false, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true]
    [true, false, false, true, false, true, false, false, true, false, false, true, true, false, true, false, true, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row158 : leafC [false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, true, false, false, false, true, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row159 : leafC [false, false, true, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, true, true, false, false] = true := by decide +kernel

theorem row160 : leafC [false, false, true, true, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, true, false, true, true, false, false] = true := by decide +kernel

theorem row161 : leafC [false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
