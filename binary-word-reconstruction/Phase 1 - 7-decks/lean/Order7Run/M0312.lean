import Order7Comp
import Order7Run.M0309

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row522 : leafC [false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, true, false, true, false, true, true, false, false, true, false, true, false, true, false, false, false, true, false, true, false, false, true, true, true, false, false, false, true, false, false, false, true]
    [false, false, false, false, true, false, false, false, true, false, false, false, true, true, true, false, false, true, false, true, false, false, false, true, false, true, false, true, false, false, true, true, false, true, false, true, true, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row523 : leafC [false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row524 : leafC [false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, true]
    [false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row525 : leafC [false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, true]
    [false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row526 : leafC [false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row527 : leafC [false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, true]
    [false, false, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
