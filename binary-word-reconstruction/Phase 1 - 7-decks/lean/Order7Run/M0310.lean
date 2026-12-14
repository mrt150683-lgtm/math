import Order7Comp
import Order7Run.M0307

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row510 : leafC [false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row511 : leafC [false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, true]
    [false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row512 : leafC [false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row513 : leafC [false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true]
    [false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row514 : leafC [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row515 : leafC [false, false, false, false, false, true, true, false, false, true, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, true]
    [false, false, false, false, true, false, false, true, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
