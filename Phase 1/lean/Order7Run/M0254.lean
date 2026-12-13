import Order7Comp
import Order7Run.M0251

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row174 : leafC [false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, true, false, false, true]
    [true, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row175 : leafC [false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true]
    [true, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row176 : leafC [false, true, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row177 : leafC [false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false, true]
    [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false] = true := by decide +kernel

theorem row178 : leafC [false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row179 : leafC [false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, true]
    [true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
