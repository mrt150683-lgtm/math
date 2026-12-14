import Order7Comp
import Order7Run.M0250

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row168 : leafC [false, true, false, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false] = true := by decide +kernel

theorem row169 : leafC [false, true, false, true, false, false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false] = true := by decide +kernel

theorem row170 : leafC [false, true, false, true, false, false, false, true, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false, true, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, true, false, true, true, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, true, true, false, false, true, false, false, false, false, true, true, false, false, true, false] = true := by decide +kernel

theorem row171 : leafC [false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row172 : leafC [false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, true]
    [true, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row173 : leafC [false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
