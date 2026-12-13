import Order7Comp
import Order7Run.M0266

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row264 : leafC [false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, true]
    [false, true, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row265 : leafC [false, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true]
    [false, true, false, false, false, false, true, false, false, true, true, false, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row266 : leafC [false, false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true]
    [false, true, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row267 : leafC [false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row268 : leafC [false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, true, true, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, true, false, false, true, true, false, true, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row269 : leafC [false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
