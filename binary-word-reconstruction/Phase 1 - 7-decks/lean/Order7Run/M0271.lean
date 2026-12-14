import Order7Comp
import Order7Run.M0268

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row276 : leafC [false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, true, true, true, false, false, false, true, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row277 : leafC [false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row278 : leafC [false, false, true, false, true, false, false, true, false, false, false, true, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row279 : leafC [false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, true, true, true, false, true, false, true, false, false, false, true, false, false, false, true]
    [false, true, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row280 : leafC [false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true, false, false, false, true]
    [false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false] = true := by decide +kernel

theorem row281 : leafC [false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, true]
    [false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
