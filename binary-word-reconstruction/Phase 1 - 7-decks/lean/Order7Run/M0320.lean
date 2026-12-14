import Order7Comp
import Order7Run.M0317

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row570 : leafC [false, true, false, false, false, false, true, true, false, true, true, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true]
    [false, false, true, true, false, false, false, false, true, false, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row571 : leafC [false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true]
    [false, false, true, true, false, true, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row572 : leafC [false, true, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true]
    [false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row573 : leafC [false, true, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, true]
    [false, false, true, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row574 : leafC [false, true, false, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, true, true, false, false, true, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true]
    [false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, false, true, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row575 : leafC [false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true]
    [false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, false, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
