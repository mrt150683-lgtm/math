import Order7Comp
import Order7Run.M0285

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row378 : leafC [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row379 : leafC [false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false, true]
    [false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row380 : leafC [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row381 : leafC [false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, true]
    [false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row382 : leafC [false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, true, false, true, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row383 : leafC [false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
