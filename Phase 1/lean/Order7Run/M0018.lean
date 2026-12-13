import Order7Split
import Order7Run.M0015

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t420 : nodeE 9 [2, 722, 261364, 94873688] [2, 692, 250384, 94211648] [2, 1, 2, 3, 3, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t422 : nodeE 11 [2, 722, 261364, 94873688] [4, 1024, 300248, 99969136] [0, 2, 1, 2, 2, 3, 3, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t427 : nodeE 7 [3, 1028, 355000, 123526304] [1, 420, 176400, 74088000] [3, 3, 3, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t429 : nodeE 8 [3, 1064, 378328, 134875376] [3, 1032, 363672, 131393232] [2, 0, 4, 3, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t431 : nodeE 9 [3, 1064, 378328, 134875376] [4, 1270, 418004, 142987912] [2, 0, 1, 4, 3, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t436 : nodeE 7 [4, 1372, 476072, 167049232] [3, 1104, 410328, 154091376] [4, 0, 4, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t438 : nodeE 9 [3, 1032, 362784, 129867648] [3, 1002, 350964, 127913688] [1, 3, 2, 1, 4, 1, 2, 2, 2] = true :=
  by decide +kernel

theorem t440 : nodeE 8 [2, 760, 288800, 109744000] [2, 762, 293364, 114089688] [2, 2, 1, 4, 1, 2, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
