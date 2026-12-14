import Order7Comp
import Order7Run.M0223

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row6 : leafC [false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, true, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row7 : leafC [false, false, true, true, true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, true, true, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row8 : leafC [false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false] = true := by decide +kernel

theorem row9 : leafC [false, false, true, true, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, true, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row10 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, true, false, true, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row11 : leafC [false, true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, true, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, true, true, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
