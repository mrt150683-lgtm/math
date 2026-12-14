import Order7Comp
import Order7Run.M0287

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row390 : leafC [false, false, false, true, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, true, true, true, true, false, false, true, true, false, false, false, false, true, false, true, true, false, false, false, false, true, true, false, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, false, true, true, false, false, false, false, true, true, false, true, false, false, false, false, true, true, false, false, true, true, true, true, false, false, false, false, true, false, true, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row391 : leafC [false, false, false, true, true, true, false, false, false, true, false, false, false, false, false, true, true, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, true, true, false, false, false, false, true]
    [false, true, false, false, false, false, true, true, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row392 : leafC [false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, false, true]
    [false, true, false, false, false, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row393 : leafC [false, false, false, false, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, true, true, false, true, false, false, true, false] = true := by decide +kernel

theorem row394 : leafC [false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, true]
    [false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row395 : leafC [false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, true, true, false, false, false, true]
    [false, false, false, false, true, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
