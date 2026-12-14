import Order7Comp
import Order7Run.M0260

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row228 : leafC [false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, true, false, false, false, true]
    [false, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row229 : leafC [false, false, false, true, true, true, false, false, false, false, false, false, true, true, false, false, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, false, true, true, true, false, false, false, false, true, false, true, false, true, false, false, true]
    [false, true, false, false, false, false, false, true, true, true, false, true, false, false, true, true, false, false, false, false, true, false, true, false, true, false, false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row230 : leafC [false, false, true, false, true, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, true, false, false, false, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row231 : leafC [false, false, false, true, true, true, false, false, false, true, false, false, false, false, true, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, true, false, true, false, false, false, true]
    [false, true, false, false, false, false, true, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row232 : leafC [false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true]
    [false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row233 : leafC [false, false, true, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, false, true, false, false, false, true]
    [false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
