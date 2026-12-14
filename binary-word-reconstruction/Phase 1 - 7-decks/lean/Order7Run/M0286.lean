import Order7Comp
import Order7Run.M0283

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row366 : leafC [false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true, true, true, false, true, false, true, false, false, true]
    [false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, true, false, true, false, true, true, false] = true := by decide +kernel

theorem row367 : leafC [false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true]
    [false, false, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row368 : leafC [false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row369 : leafC [false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row370 : leafC [false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true]
    [false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row371 : leafC [false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
