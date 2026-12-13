import Order7Split
import Order7Run.M0074

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1775 : nodeE 7 [3, 1236, 538632, 248199984] [3, 1304, 571288, 252094256] [2, 4, 1, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1776 : nodeE 7 [3, 1236, 538632, 248199984] [4, 1610, 664924, 280746872] [1, 4, 1, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1779 : nodeE 9 [4, 1370, 529924, 230796872] [3, 1266, 543852, 237223944] [3, 3, 3, 1, 2, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1782 : nodeE 8 [3, 1164, 491976, 225501840] [3, 1266, 543852, 237223944] [2, 4, 1, 2, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1785 : nodeE 11 [4, 1184, 439528, 197310176] [2, 924, 426888, 197222256] [3, 3, 3, 2, 2, 2, 2, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1790 : nodeE 7 [1, 552, 304704, 168196608] [3, 1230, 520524, 225874872] [1, 2, 2, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1793 : nodeE 6 [2, 932, 449104, 223068608] [4, 1608, 660816, 277225632] [0, 3, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1796 : nodeE 7 [3, 1278, 574740, 270937224] [4, 1684, 715688, 306966256] [3, 2, 0, 3, 0, 2, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
