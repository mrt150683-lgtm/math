import Order7Comp
import Order7Run.M0300

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row468 : leafC [false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true]
    [false, false, false, false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row469 : leafC [false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true]
    [false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row470 : leafC [false, false, false, true, true, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, true]
    [false, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, false, true, false] = true := by decide +kernel

theorem row471 : leafC [false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true]
    [false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row472 : leafC [false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true]
    [false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row473 : leafC [false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, true]
    [false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, true, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
