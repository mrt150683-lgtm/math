import Order7Comp
import Order7Run.M0297

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row450 : leafC [false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, true, false, false, true]
    [false, false, false, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row451 : leafC [false, false, false, true, false, false, true, false, false, true, true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, true]
    [false, false, false, false, true, true, false, true, false, false, false, false, true, false, true, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, true, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row452 : leafC [false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true]
    [false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row453 : leafC [false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, true]
    [false, false, false, false, true, true, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row454 : leafC [false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true]
    [false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row455 : leafC [false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, true]
    [false, false, false, false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
