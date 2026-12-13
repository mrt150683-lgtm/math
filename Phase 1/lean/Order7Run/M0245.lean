import Order7Comp
import Order7Run.M0242

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row120 : leafC [false, true, true, false, false, false, true, false, false, false, true, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, true]
    [true, false, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row121 : leafC [false, true, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, true]
    [true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row122 : leafC [false, true, true, false, false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, false, true, true, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true]
    [true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row123 : leafC [false, true, true, false, false, true, false, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, true, false, false, true]
    [true, false, false, true, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, false, true, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row124 : leafC [false, true, true, false, false, true, false, false, false, false, true, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, true, false, false, true, true, false, false, false, true, false, false, true]
    [true, false, false, true, false, false, false, true, true, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, true, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row125 : leafC [false, true, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true]
    [true, false, false, true, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
