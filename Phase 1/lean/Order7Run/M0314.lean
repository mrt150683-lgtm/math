import Order7Comp
import Order7Run.M0311

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row534 : leafC [false, false, true, false, true, false, true, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, false, true, false, false, false, false, true]
    [false, true, false, false, false, true, false, true, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, true, true, false, false, false, false, true, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row535 : leafC [false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row536 : leafC [false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row537 : leafC [false, false, false, false, true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, true]
    [false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row538 : leafC [false, false, true, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true]
    [false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row539 : leafC [false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, true]
    [false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
