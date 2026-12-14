import Order7Split
import Order7Run.M0019

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t529 : nodeE 10 [2, 482, 118084, 29384648] [2, 480, 115200, 27648000] [3, 0, 3, 2, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t531 : nodeE 10 [1, 272, 73984, 20123648] [2, 450, 101700, 23085000] [1, 1, 3, 2, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t535 : nodeE 10 [1, 306, 93636, 28652616] [3, 722, 175684, 43208648] [1, 1, 1, 3, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t540 : nodeE 9 [2, 582, 174564, 53825688] [2, 612, 187272, 57305232] [3, 2, 0, 3, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t543 : nodeE 9 [2, 582, 174564, 53825688] [3, 850, 241604, 68899912] [3, 0, 1, 3, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t545 : nodeE 10 [1, 342, 116964, 40001688] [2, 578, 167620, 48776264] [2, 2, 1, 1, 3, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t547 : nodeE 9 [1, 342, 116964, 40001688] [3, 818, 225220, 62600264] [1, 1, 1, 3, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
