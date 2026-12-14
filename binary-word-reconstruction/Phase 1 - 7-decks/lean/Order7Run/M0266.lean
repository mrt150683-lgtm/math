import Order7Comp
import Order7Run.M0263

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row246 : leafC [false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row247 : leafC [false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row248 : leafC [false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row249 : leafC [false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, true, true, true, false, false, false, true, false, false, true, false, false, false, true]
    [false, true, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, true, true, false, false, false, true, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row250 : leafC [false, false, true, true, false, true, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, true, false, true, false, false, true]
    [false, true, false, false, true, false, true, true, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row251 : leafC [false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, true]
    [false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, true, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
