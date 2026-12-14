import Order7Comp
import Order7Run.M0284

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row372 : leafC [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row373 : leafC [false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by decide +kernel

theorem row374 : leafC [false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true]
    [false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row375 : leafC [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row376 : leafC [false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, true, true, false, true, false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, true]
    [false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row377 : leafC [false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, true]
    [false, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
