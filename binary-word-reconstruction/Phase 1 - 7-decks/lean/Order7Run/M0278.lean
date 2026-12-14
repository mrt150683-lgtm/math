import Order7Comp
import Order7Run.M0275

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row318 : leafC [false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, true, true, false, true, false, false, true]
    [false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row319 : leafC [false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, false, false, false, true, false, true, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row320 : leafC [false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row321 : leafC [false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true]
    [false, false, true, false, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, true, true, false] = true := by decide +kernel

theorem row322 : leafC [false, false, false, true, true, false, true, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, true, false, false, true, true, false, true, true, true, false, false, false, false, true, false, false, true, true, false, true, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, true, false, true, true, false, false, true, false, false, false, false, true, true, true, false, true, true, false, false, true, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

theorem row323 : leafC [false, false, false, true, true, false, true, false, false, false, false, true, false, true, false, true, false, true, true, false, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, true, false, true, false, false, true, true, false, false, true, false, false, true]
    [false, false, true, false, false, true, false, false, true, true, false, false, true, false, true, false, false, false, false, true, true, true, false, true, false, true, false, true, false, false, false, true, true, false, true, false, true, false, true, false, false, false, false, true, false, true, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
