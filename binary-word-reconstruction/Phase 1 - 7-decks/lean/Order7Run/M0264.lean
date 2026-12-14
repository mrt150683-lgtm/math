import Order7Comp
import Order7Run.M0261

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row234 : leafC [false, false, true, true, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, true]
    [false, true, false, false, true, false, false, true, true, false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row235 : leafC [false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, true, false, false, false, true, false, true, false, true, false, false, true]
    [false, true, false, false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row236 : leafC [false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, true, true, true, true, false, false, false, false, false, false, true, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, true]
    [false, true, false, false, false, true, false, false, true, false, false, false, true, true, true, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row237 : leafC [false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true]
    [false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row238 : leafC [false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, true]
    [false, true, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row239 : leafC [false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true]
    [false, true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
