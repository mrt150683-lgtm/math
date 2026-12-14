import Order7Comp
import Order7Run.M0238

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row96 : leafC [false, true, false, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row97 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row98 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row99 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row100 : leafC [false, true, false, true, false, false, true, false, true, false, false, false, false, false, true, false, true, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, true, false, false, true, false, false, true, false, false, false, true]
    [true, false, false, false, true, false, false, true, false, false, true, false, true, true, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false, true, false, true, false, false, false, false, false, true, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row101 : leafC [false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, true, true, true, false, false, true, true, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true]
    [true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, true, true, true, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
