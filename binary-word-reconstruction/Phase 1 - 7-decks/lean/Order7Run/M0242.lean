import Order7Comp
import Order7Run.M0239

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row102 : leafC [false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true, false, true, false, true, false, false, false, true]
    [true, false, false, false, true, false, true, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row103 : leafC [false, true, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true]
    [true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row104 : leafC [false, true, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row105 : leafC [false, true, false, true, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row106 : leafC [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row107 : leafC [false, true, false, true, false, false, true, false, false, false, false, false, false, true, true, false, true, false, false, true, false, true, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, true, false, true, false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
