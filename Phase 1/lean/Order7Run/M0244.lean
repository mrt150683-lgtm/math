import Order7Comp
import Order7Run.M0241

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row114 : leafC [false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, false, true, false, true, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row115 : leafC [false, true, false, true, true, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true]
    [true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row116 : leafC [false, true, false, true, true, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, true]
    [true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, true, true, true, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row117 : leafC [false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, true, true, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, false, true]
    [true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, true, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row118 : leafC [false, true, true, false, false, false, true, false, false, true, false, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, false, true]
    [true, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row119 : leafC [false, true, true, false, false, false, true, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, true]
    [true, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
