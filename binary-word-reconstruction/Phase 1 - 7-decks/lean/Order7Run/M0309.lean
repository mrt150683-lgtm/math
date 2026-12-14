import Order7Comp
import Order7Run.M0306

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row504 : leafC [false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row505 : leafC [false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row506 : leafC [false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, true, false, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row507 : leafC [false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row508 : leafC [false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row509 : leafC [false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
