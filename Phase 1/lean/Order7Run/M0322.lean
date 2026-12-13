import Order7Comp
import Order7Run.M0319

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row582 : leafC [false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false, false, true]
    [false, false, true, true, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row583 : leafC [false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, true]
    [false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row584 : leafC [false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, true, false, false, true, false, false, true]
    [false, false, true, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row585 : leafC [false, true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, true, false, true, true, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row586 : leafC [false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, true]
    [false, false, true, false, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row587 : leafC [false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, true]
    [false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
