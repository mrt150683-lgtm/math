import Order7Comp
import Order7Run.M0230

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row48 : leafC [false, true, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row49 : leafC [false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row50 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row51 : leafC [false, true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row52 : leafC [false, true, true, false, true, false, false, false, false, false, true, true, false, false, false, true, false, true, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, true]
    [true, false, false, true, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row53 : leafC [false, true, true, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
