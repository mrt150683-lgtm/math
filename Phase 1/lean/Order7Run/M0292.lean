import Order7Comp
import Order7Run.M0289

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row402 : leafC [false, false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, true]
    [false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row403 : leafC [false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row404 : leafC [false, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row405 : leafC [false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row406 : leafC [false, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, true, false, false, false, true]
    [false, false, false, false, true, false, false, false, true, true, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row407 : leafC [false, false, false, false, false, true, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
