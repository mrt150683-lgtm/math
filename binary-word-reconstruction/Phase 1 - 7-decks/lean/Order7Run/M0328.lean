import Order7Comp
import Order7Run.M0325

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row618 : leafC [false, true, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, true]
    [false, false, true, true, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, false] = true := by decide +kernel

theorem row619 : leafC [false, false, false, false, true, true, false, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, false, false, true, true, true, false, true, true, false, false, false, false, false, true]
    [false, false, false, true, false, false, true, false, false, false, false, true, true, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, true, true, false, false, false, false, false, false, false, true, true, true, false, false] = true := by decide +kernel

theorem row620 : leafC [false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, false, true]
    [false, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false] = true := by decide +kernel

theorem row621 : leafC [false, true, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, true]
    [false, false, true, true, false, true, false, false, false, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, true, false, true, false] = true := by decide +kernel

theorem row622 : leafC [false, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, true, true, true, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, true]
    [false, false, true, false, true, true, false, false, false, false, true, false, false, true, false, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

theorem row623 : leafC [false, true, false, false, false, false, true, true, true, false, true, false, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true]
    [false, false, true, false, true, true, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, true, true, false, true, false] = true := by decide +kernel

end SevenDeck.Order7.Run
