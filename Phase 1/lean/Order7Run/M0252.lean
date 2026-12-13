import Order7Comp
import Order7Run.M0249

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row162 : leafC [false, true, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, true, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, true]
    [true, false, false, false, true, false, false, true, false, true, false, false, false, true, true, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row163 : leafC [false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row164 : leafC [false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, false] = true := by decide +kernel

theorem row165 : leafC [false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, false] = true := by decide +kernel

theorem row166 : leafC [false, true, true, false, false, false, true, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true]
    [true, false, false, false, true, true, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row167 : leafC [false, true, true, false, false, false, true, true, false, false, true, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, false, false, true]
    [true, false, false, false, true, true, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
