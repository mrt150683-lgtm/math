import Order7Comp
import Order7Run.M0282

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row360 : leafC [false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row361 : leafC [false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, true, false, false, false, true]
    [false, false, false, true, false, false, false, true, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, true, true, false, false, true, false, true, false, false, false, false, true, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row362 : leafC [false, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, true, false, false, false, true]
    [false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, true, false] = true := by decide +kernel

theorem row363 : leafC [false, false, false, false, false, true, true, false, false, true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, true, false, true, true, false, true, false, false, false, true]
    [false, false, false, false, true, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, true, false, false, true, false, false, true, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row364 : leafC [false, false, false, false, false, true, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, true, false, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true]
    [false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, false, true, false, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row365 : leafC [false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, true, true, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, true]
    [false, false, false, true, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
