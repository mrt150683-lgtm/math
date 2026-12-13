import Order7Comp
import Order7Run.M0304

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row492 : leafC [false, false, false, false, true, true, false, true, false, true, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true]
    [false, false, false, true, false, false, true, false, true, false, true, true, true, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row493 : leafC [false, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row494 : leafC [false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true]
    [false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row495 : leafC [false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row496 : leafC [false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row497 : leafC [false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
