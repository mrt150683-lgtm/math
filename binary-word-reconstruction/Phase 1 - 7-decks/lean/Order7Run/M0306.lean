import Order7Comp
import Order7Run.M0303

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row486 : leafC [false, false, false, true, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, false, false, true, true, false, false, true, false, false, true]
    [false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, true, false, true, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row487 : leafC [false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, true, true, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true, true, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row488 : leafC [false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row489 : leafC [false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row490 : leafC [false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, true, false, true, false, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, false, true, false, true, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row491 : leafC [false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
