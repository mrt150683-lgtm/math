import Order7Comp
import Order7Run.M0267

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row270 : leafC [false, false, true, false, true, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, true, false, false, false, true, true, true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row271 : leafC [false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row272 : leafC [false, false, true, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row273 : leafC [false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row274 : leafC [false, false, true, false, true, false, true, false, false, true, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, true, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row275 : leafC [false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
