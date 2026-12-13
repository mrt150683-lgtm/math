import Order7Comp
import Order7Run.M0276

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row324 : leafC [false, false, false, true, true, false, true, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, false, true, true, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, true, true, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row325 : leafC [false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row326 : leafC [false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row327 : leafC [false, false, false, true, true, false, false, true, false, false, true, false, false, true, false, false, true, true, true, false, true, false, true, false, false, false, true, false, false, true, false, false, false, true, false, true, true, false, false, true, false, false, true, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, true, false, false, true, true, false, true, true, false, false, false, true, false, true, false, false, true, false, false, true, true, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row328 : leafC [false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, true]
    [false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row329 : leafC [false, false, false, true, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, true]
    [false, false, true, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
