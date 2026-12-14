import Order7Comp
import Order7Run.M0305

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row498 : leafC [false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row499 : leafC [false, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row500 : leafC [false, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row501 : leafC [false, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true]
    [false, false, false, true, false, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row502 : leafC [false, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, true]
    [false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row503 : leafC [false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
