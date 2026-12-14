import Order7Comp
import Order7Run.M0256

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row204 : leafC [false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, true, true, true, false, false, false, false, true]
    [true, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row205 : leafC [false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, true, true, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, true, false, false, false, false, false, true]
    [true, false, false, true, false, false, false, false, true, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row206 : leafC [false, true, true, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true]
    [true, false, false, false, true, false, false, true, false, false, false, false, true, true, false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row207 : leafC [false, true, true, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true]
    [true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row208 : leafC [false, true, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, true, false, true, false, false, false, false, true]
    [true, false, false, false, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row209 : leafC [false, true, true, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, true, true, true, false, false, false, false, false, true]
    [true, false, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, true, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
