import Order7Comp
import Order7Run.M0273

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row306 : leafC [false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row307 : leafC [false, false, false, true, true, false, true, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, true, false, false, false, true]
    [false, false, true, false, false, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row308 : leafC [false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, true, true, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, true]
    [false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row309 : leafC [false, false, false, true, true, false, false, false, false, true, true, false, false, true, false, false, true, false, false, false, true, true, true, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true]
    [false, false, true, false, false, false, true, false, true, false, false, true, true, false, false, true, false, false, false, true, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row310 : leafC [false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true]
    [false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row311 : leafC [false, false, false, true, true, false, true, false, false, true, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, true, false, false, false, true]
    [false, false, true, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
