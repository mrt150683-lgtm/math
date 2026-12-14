import Order7Comp
import Order7Run.M0277

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row330 : leafC [false, false, false, true, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, true]
    [false, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row331 : leafC [false, false, false, true, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, true, false, false, false, true, true, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row332 : leafC [false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row333 : leafC [false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false, true, false, false, true]
    [false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row334 : leafC [false, false, false, true, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, false, true, true, false, true, false, false, true]
    [false, false, true, false, false, true, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, true, true, false, false, false, true, false, false, false, false, true, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row335 : leafC [false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, true]
    [false, false, true, false, false, false, true, true, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
