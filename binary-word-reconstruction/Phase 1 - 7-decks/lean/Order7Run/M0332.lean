import Order7Comp
import Order7Run.M0329

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row642 : leafC [true, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, true, true, false, false, true, false, true, false, false, false, false, false, true, false, true, true, false, true, false, true, false, false, true]
    [false, true, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, false, false, true, false, true, false, true, true, false] = true := by decide +kernel

theorem row643 : leafC [true, false, false, true, false, true, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, true, true, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, true, false, false, true, false, false, true]
    [false, true, true, false, true, false, true, false, false, true, false, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row644 : leafC [true, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true]
    [false, true, true, false, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row645 : leafC [true, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, false, false, true, false, false, true, false, false, true]
    [false, true, true, false, false, true, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row646 : leafC [true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, true]
    [false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
