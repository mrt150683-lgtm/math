import Order7Run.R094Top

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem g94_7 : (N94_7).all (fun r => check (baseC P94 Q94) ((mkComp P94 Q94).2.2.drop 6)
    r.1 r.2.1 r.2.2) = true := by decide +kernel

end SevenDeck.Order7.Run
