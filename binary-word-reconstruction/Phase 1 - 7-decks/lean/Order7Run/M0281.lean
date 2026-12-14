import Order7Comp
import Order7Run.M0278

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row336 : leafC [false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, true, false, true, false, false, true]
    [false, false, true, false, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row337 : leafC [false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, true]
    [false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false] = true := by decide +kernel

theorem row338 : leafC [false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, true, false, true, false, false, true]
    [false, false, true, false, false, false, true, true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, true, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row339 : leafC [false, false, false, true, true, false, false, true, false, false, true, false, false, true, false, false, true, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, true, false, false, true, true, false, true, true, false, false, false, true, false, false, false, true, true, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row340 : leafC [false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row341 : leafC [false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, false, true, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
