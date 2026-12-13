import Order7Comp
import Order7Run.M0274

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row312 : leafC [false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true]
    [false, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row313 : leafC [false, false, false, true, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, true, true, true, false, false, false, false, true, true, false, false, false, true]
    [false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row314 : leafC [false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, true]
    [false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row315 : leafC [false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, true, false, true, false, false, false, true]
    [false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row316 : leafC [false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, true]
    [false, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row317 : leafC [false, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, false, true]
    [false, false, true, false, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
