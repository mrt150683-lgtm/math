import Order7Comp
import Order7Run.M0259

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row222 : leafC [false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, true, true, true, true, false, true, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row223 : leafC [false, true, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, true]
    [true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false] = true := by decide +kernel

theorem row224 : leafC [false, true, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, true]
    [true, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row225 : leafC [false, true, true, false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, true, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, false, false, true]
    [true, false, false, true, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row226 : leafC [false, true, true, false, false, true, false, false, true, true, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, true, true, false, false, true, true, true, true, false, false, false, false, false, true]
    [true, false, false, true, false, false, true, true, false, false, false, true, false, true, true, false, false, false, false, true, true, false, false, false, false, false, true, false, false, true, true, false, true, true, false, false, true, true, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row227 : leafC [false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, true]
    [false, true, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
