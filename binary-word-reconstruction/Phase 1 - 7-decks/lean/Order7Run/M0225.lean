import Order7Comp
import Order7Run.M0222

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row0 : leafC [false, false, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, true, false, false, false, true, true, false, false, true, false, false, true]
    [true, false, false, false, false, false, true, true, true, true, false, false, true, true, false, false, false, false, false, true, true, false, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, true, true, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row1 : leafC [false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, true, false, false, true]
    [true, false, false, false, false, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row2 : leafC [false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, true, false, true, false, false, false, true]
    [true, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row3 : leafC [false, false, true, true, true, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row4 : leafC [false, false, true, true, true, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, false, true, true, true, false, true, false, true, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row5 : leafC [false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
