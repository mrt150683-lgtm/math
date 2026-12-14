import Order7Split
import Order7Run.M0005

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t196 : nodeE 7 [5, 1990, 809324, 335618872] [4, 1688, 725800, 317731904] [3, 1, 4, 0, 4, 1, 2] = true :=
  by decide +kernel

theorem t197 : nodeE 7 [6, 2296, 902960, 364271488] [4, 1688, 725800, 317731904] [4, 1, 4, 0, 4, 1, 2] = true :=
  by decide +kernel

theorem t199 : nodeE 8 [5, 1956, 789672, 327089904] [4, 1652, 702472, 306382832] [3, 1, 2, 4, 0, 4, 1, 2] = true :=
  by decide +kernel

theorem t201 : nodeE 8 [4, 1684, 715688, 306966256] [4, 1618, 682820, 297853864] [1, 2, 2, 4, 0, 4, 1, 2] = true :=
  by decide +kernel

theorem t204 : nodeE 8 [5, 2026, 832652, 346967944] [6, 2230, 870092, 355159096] [1, 0, 3, 4, 0, 4, 1, 2] = true :=
  by decide +kernel

theorem t209 : nodeE 8 [4, 1608, 660816, 277225632] [3, 1306, 576836, 258514216] [2, 2, 4, 1, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t211 : nodeE 7 [5, 1914, 754452, 305878248] [3, 1306, 576836, 258514216] [3, 4, 1, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t213 : nodeE 6 [3, 1266, 543852, 237223944] [3, 1306, 576836, 258514216] [3, 1, 1, 4, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
