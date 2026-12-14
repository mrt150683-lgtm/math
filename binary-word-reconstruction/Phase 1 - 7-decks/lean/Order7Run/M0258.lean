import Order7Comp
import Order7Run.M0255

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row198 : leafC [false, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, true]
    [true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row199 : leafC [false, true, true, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, true, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, false, false, false, true]
    [true, false, false, false, true, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, true, false, true, true, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row200 : leafC [false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, false, true]
    [true, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row201 : leafC [false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, true]
    [true, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row202 : leafC [false, true, true, false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, true, true, false, false, false, false, true, true, false, true, false, false, false, false, true]
    [true, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, true, false, true, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row203 : leafC [false, true, true, false, false, false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true]
    [true, false, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
