import Order7Split
import Order7Run.M0022

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t596 : nodeE 11 [4, 1024, 300248, 99969136] [2, 722, 261364, 94873688] [4, 2, 3, 2, 2, 1, 1, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t600 : nodeE 9 [2, 692, 250384, 94211648] [2, 722, 261364, 94873688] [2, 3, 2, 1, 1, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t603 : nodeE 8 [2, 726, 270036, 102740616] [3, 994, 335348, 114997336] [1, 3, 1, 1, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t605 : nodeE 7 [1, 420, 176400, 74088000] [3, 1028, 355000, 123526304] [1, 1, 1, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t607 : nodeE 8 [2, 692, 250384, 94211648] [3, 992, 331672, 112177232] [3, 0, 2, 1, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t609 : nodeE 7 [1, 420, 176400, 74088000] [2, 686, 238036, 83524616] [1, 2, 1, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t612 : nodeE 7 [1, 420, 176400, 74088000] [3, 990, 327564, 108655992] [1, 0, 2, 3, 2, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
