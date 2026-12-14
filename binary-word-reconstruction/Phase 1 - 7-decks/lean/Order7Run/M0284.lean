import Order7Comp
import Order7Run.M0281

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row354 : leafC [false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row355 : leafC [false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, true, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row356 : leafC [false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row357 : leafC [false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row358 : leafC [false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, true]
    [false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row359 : leafC [false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, true, false, false, true, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
