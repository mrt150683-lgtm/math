import Order7Comp
import Order7Run.M0224

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row12 : leafC [false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row13 : leafC [false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, true, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, true, false, true, false, true, false, false, true]
    [true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row14 : leafC [false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, true, false, false, true]
    [true, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row15 : leafC [false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true]
    [true, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row16 : leafC [false, true, false, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row17 : leafC [false, true, false, false, true, true, false, false, false, false, false, true, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, true, false, true, false, true, false, false, true]
    [true, false, false, false, false, false, true, true, true, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
