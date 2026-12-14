import Order7Comp
import Order7Run.M0327

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row630 : leafC [false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, true]
    [false, false, false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row631 : leafC [false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true]
    [false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, false] = true := by decide +kernel

theorem row632 : leafC [false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, true]
    [false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row633 : leafC [false, true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true]
    [false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row634 : leafC [true, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, true, false, true, false, false, false, true]
    [false, true, true, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, true, false, true, false, false, false, true, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row635 : leafC [true, false, false, false, true, false, true, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true]
    [false, true, true, false, false, false, false, true, true, false, false, false, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
