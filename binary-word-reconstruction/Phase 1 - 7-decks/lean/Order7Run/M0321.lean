import Order7Comp
import Order7Run.M0318

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row576 : leafC [false, true, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true]
    [false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, true, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row577 : leafC [false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, true]
    [false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false] = true := by decide +kernel

theorem row578 : leafC [false, true, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true]
    [false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row579 : leafC [false, true, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false, true]
    [false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row580 : leafC [false, true, false, false, false, false, true, true, false, true, true, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, true, false, false, true]
    [false, false, true, true, false, false, false, false, true, false, false, true, true, true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row581 : leafC [false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, true, false, true, true, true, false, false, false, false, false, true]
    [false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

end SevenDeck.Order7.Run
