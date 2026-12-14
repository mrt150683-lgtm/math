import Order7Comp
import Order7Run.M0232

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row60 : leafC [false, true, true, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false, true, false, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, true, true, false, false, false, true]
    [true, false, false, true, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row61 : leafC [false, true, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row62 : leafC [false, true, false, false, true, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true]
    [true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row63 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row64 : leafC [false, true, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, true, false, true, false, false, true, false, false, false, true]
    [true, false, false, true, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, true, false, false, true, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row65 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, true, false, false, false, true]
    [true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
