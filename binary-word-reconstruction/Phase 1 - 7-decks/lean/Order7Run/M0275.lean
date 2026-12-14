import Order7Comp
import Order7Run.M0272

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row300 : leafC [false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, true, false, true, false, false, false, true]
    [false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row301 : leafC [false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, true, false, false, false, true]
    [false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row302 : leafC [false, false, false, true, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row303 : leafC [false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row304 : leafC [false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row305 : leafC [false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
