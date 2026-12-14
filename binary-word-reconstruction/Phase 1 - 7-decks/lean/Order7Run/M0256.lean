import Order7Comp
import Order7Run.M0253

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row186 : leafC [false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, true]
    [true, false, false, true, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row187 : leafC [false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, true, true, false, false, true, false, false, false, false, true]
    [true, false, false, true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row188 : leafC [false, true, true, false, false, true, false, false, false, true, false, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, false, false, false, false, true]
    [true, false, false, true, false, false, false, true, true, false, true, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, true, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row189 : leafC [false, true, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, true]
    [true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row190 : leafC [false, true, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, true]
    [true, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row191 : leafC [false, true, true, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, true]
    [true, false, false, true, false, true, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
