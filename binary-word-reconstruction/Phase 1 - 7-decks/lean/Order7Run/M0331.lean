import Order7Comp
import Order7Run.M0328

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row636 : leafC [true, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, true, true, true, false, false, false, true, true, false, false, false, true]
    [false, true, true, false, false, false, false, false, true, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, true, false, false, false, false, true, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row637 : leafC [true, false, false, false, true, true, false, false, false, true, true, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, true]
    [false, true, true, false, false, false, true, true, false, false, false, false, true, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row638 : leafC [true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, false, true]
    [false, true, true, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row639 : leafC [true, false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true]
    [false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row640 : leafC [true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, true]
    [false, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row641 : leafC [true, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true]
    [false, true, true, false, true, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
