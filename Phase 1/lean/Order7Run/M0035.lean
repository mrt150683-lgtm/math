import Order7Split
import Order7Run.M0032

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t815 : nodeE 6 [3, 1306, 576836, 258514216] [3, 1266, 543852, 237223944] [1, 3, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t818 : nodeE 8 [6, 2230, 870092, 355159096] [5, 2026, 832652, 346967944] [3, 4, 1, 0, 4, 0, 3, 2] = true :=
  by decide +kernel

theorem t821 : nodeE 8 [4, 1618, 682820, 297853864] [4, 1684, 715688, 306966256] [3, 2, 2, 0, 4, 0, 3, 2] = true :=
  by decide +kernel

theorem t823 : nodeE 8 [4, 1652, 702472, 306382832] [5, 1956, 789672, 327089904] [1, 3, 2, 0, 4, 0, 3, 2] = true :=
  by decide +kernel

theorem t826 : nodeE 7 [4, 1688, 725800, 317731904] [5, 1990, 809324, 335618872] [1, 3, 0, 4, 0, 3, 2] = true :=
  by decide +kernel

theorem t827 : nodeE 7 [4, 1688, 725800, 317731904] [6, 2296, 902960, 364271488] [0, 3, 0, 4, 0, 3, 2] = true :=
  by decide +kernel

theorem t830 : nodeE 8 [4, 1652, 702472, 306382832] [5, 1988, 805216, 332097632] [2, 3, 0, 1, 4, 0, 3, 2] = true :=
  by decide +kernel

theorem t832 : nodeE 7 [5, 1958, 796108, 335035448] [5, 1988, 805216, 332097632] [4, 0, 1, 4, 0, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
