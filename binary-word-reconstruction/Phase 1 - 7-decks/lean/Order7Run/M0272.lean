import Order7Comp
import Order7Run.M0269

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row282 : leafC [false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true]
    [false, true, false, false, false, false, true, false, false, true, true, true, true, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row283 : leafC [false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, false, true]
    [false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row284 : leafC [false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, true, true, false, true, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, true, false, true, true, true, true, false, false, true, false, false, false, false, true]
    [false, true, false, false, false, false, true, false, false, true, true, true, true, false, true, false, false, true, false, false, false, false, true, true, false, false, false, true, true, false, true, false, true, true, false, true, false, false, false, false, true, true, false, true, false, false, true, false] = true := by decide +kernel

theorem row285 : leafC [false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, true, true, true, true, false, false, true, false, false, false, false, true]
    [false, true, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false, true, true, false, true, false, false, false, false, true, true, false, true, false, false, true, false] = true := by decide +kernel

theorem row286 : leafC [false, false, true, true, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true]
    [false, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row287 : leafC [false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true]
    [false, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
