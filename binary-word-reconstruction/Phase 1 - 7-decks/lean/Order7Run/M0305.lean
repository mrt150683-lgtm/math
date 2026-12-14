import Order7Comp
import Order7Run.M0302

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row480 : leafC [false, false, false, false, false, false, true, true, false, false, true, false, false, true, false, false, false, false, true, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, true]
    [false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row481 : leafC [false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, true, false, false, true]
    [false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, true, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row482 : leafC [false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true]
    [false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row483 : leafC [false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, true]
    [false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row484 : leafC [false, false, false, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, true]
    [false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row485 : leafC [false, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, true]
    [false, false, false, false, true, true, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
