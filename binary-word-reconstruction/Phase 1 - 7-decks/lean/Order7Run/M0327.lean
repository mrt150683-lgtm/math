import Order7Comp
import Order7Run.M0324

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row612 : leafC [false, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true]
    [false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row613 : leafC [false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true]
    [false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row614 : leafC [false, true, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, true]
    [false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row615 : leafC [false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, true]
    [false, false, true, true, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row616 : leafC [false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row617 : leafC [false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true]
    [false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
