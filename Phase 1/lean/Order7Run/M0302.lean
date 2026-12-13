import Order7Comp
import Order7Run.M0299

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row462 : leafC [false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false] = true := by decide +kernel

theorem row463 : leafC [false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true]
    [false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row464 : leafC [false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, true]
    [false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row465 : leafC [false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, true]
    [false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row466 : leafC [false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row467 : leafC [false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, true]
    [false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
