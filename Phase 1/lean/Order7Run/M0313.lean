import Order7Comp
import Order7Run.M0310

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row528 : leafC [false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, true]
    [false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row529 : leafC [false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row530 : leafC [false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, false, false, true, false, true, true, true, true, true, false, false, false, false, false, false, true, false, true, true, false, false, true, true, false, true, false, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, true, false, true, false, false, false, false, false, false, true, true, true, true, true, false, true, false, false, true, false, false, false, true, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row531 : leafC [false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, true]
    [false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row532 : leafC [false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row533 : leafC [false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, true]
    [false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
