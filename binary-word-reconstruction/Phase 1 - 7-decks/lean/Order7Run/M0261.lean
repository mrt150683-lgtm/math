import Order7Comp
import Order7Run.M0258

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row216 : leafC [false, true, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, true, false, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row217 : leafC [false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row218 : leafC [false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row219 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, true, true, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row220 : leafC [false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, true, false, true, true, false, false, false, false, true]
    [true, false, false, false, false, false, true, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row221 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, true, true, true, true, false, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false] = true := by decide +kernel

end SevenDeck.Order7.Run
