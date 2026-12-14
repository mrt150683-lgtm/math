import Order7Comp
import Order7Run.M0265

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row258 : leafC [false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, true]
    [false, true, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row259 : leafC [false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true]
    [false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row260 : leafC [false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true]
    [false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row261 : leafC [false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, true]
    [false, true, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row262 : leafC [false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, true, true, false, false, true, false, false, false, false, true]
    [false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row263 : leafC [false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true]
    [false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
