import Order7Comp
import Order7Run.M0254

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row192 : leafC [false, true, true, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, true, true, false, false, false, false, false, true]
    [true, false, false, true, false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row193 : leafC [false, true, true, false, true, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true]
    [true, false, false, true, false, true, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row194 : leafC [false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, true, false, true, true, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true]
    [true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, true, true, true, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row195 : leafC [false, true, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true]
    [true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row196 : leafC [false, true, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, true]
    [true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row197 : leafC [false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true]
    [true, false, false, true, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
