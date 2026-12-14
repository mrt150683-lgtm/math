import Order7Comp
import Order7Run.M0271

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row294 : leafC [false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, true, true, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, true, true, false, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, true, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row295 : leafC [false, false, false, true, true, false, false, false, false, true, false, false, true, true, false, true, true, false, false, false, false, false, true, false, false, true, true, false, true, false, true, true, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, true, true, false, true, true, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row296 : leafC [false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row297 : leafC [false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, true]
    [false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row298 : leafC [false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row299 : leafC [false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
