import Order7Comp
import Order7Run.M0235

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row78 : leafC [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, false, true, true, false, false, false, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row79 : leafC [false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, true, true, false, false, true, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row80 : leafC [false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true]
    [true, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row81 : leafC [false, true, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row82 : leafC [false, true, true, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, true]
    [true, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, true, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row83 : leafC [false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false] = true := by decide +kernel

end SevenDeck.Order7.Run
