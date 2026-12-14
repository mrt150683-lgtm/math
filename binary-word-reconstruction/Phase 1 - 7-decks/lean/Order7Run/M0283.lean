import Order7Comp
import Order7Run.M0280

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row348 : leafC [false, false, false, true, true, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, true, true, false, false, true, false, false, true, false, true, false, false, false, true, true, false, true, true, false, false, true, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, true, false, false, true, false, false, true, true, false, true, false, false, false, true, false, false, true, false, false, false, true, false, true, false, true, true, true, false, false, true, false, false, true, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row349 : leafC [false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row350 : leafC [false, false, false, true, true, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true]
    [false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row351 : leafC [false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, true, true, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row352 : leafC [false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row353 : leafC [false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
