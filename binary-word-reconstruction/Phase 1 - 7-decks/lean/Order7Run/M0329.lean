import Order7Comp
import Order7Run.M0326

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row624 : leafC [false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, true]
    [false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row625 : leafC [false, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, false, true]
    [false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row626 : leafC [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, true]
    [false, false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row627 : leafC [false, true, false, false, false, false, true, true, true, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true]
    [false, false, true, false, true, true, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row628 : leafC [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, true, true, true, true, false, false, false, false, false, true]
    [false, false, false, false, false, true, false, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row629 : leafC [false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, true]
    [false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

end SevenDeck.Order7.Run
