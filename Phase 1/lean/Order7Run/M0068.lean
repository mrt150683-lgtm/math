import Order7Split
import Order7Run.M0065

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1570 : nodeE 7 [2, 972, 481104, 242284608] [4, 1580, 656752, 285470576] [0, 2, 2, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1574 : nodeE 8 [5, 1970, 825124, 365148872] [5, 2070, 875244, 377911032] [3, 3, 1, 0, 4, 1, 1, 3] = true :=
  by decide +kernel

theorem t1576 : nodeE 7 [5, 2004, 844776, 373677840] [5, 2070, 875244, 377911032] [4, 1, 0, 4, 1, 1, 3] = true :=
  by decide +kernel

theorem t1578 : nodeE 7 [3, 1392, 657504, 316372608] [5, 2034, 851916, 366561960] [1, 2, 0, 4, 1, 1, 3] = true :=
  by decide +kernel

theorem t1580 : nodeE 6 [3, 1392, 657504, 316372608] [6, 2412, 992208, 417912720] [0, 0, 4, 1, 1, 3] = true :=
  by decide +kernel

theorem t1582 : nodeE 6 [3, 1392, 657504, 316372608] [5, 2032, 847808, 363040720] [0, 1, 4, 1, 1, 3] = true :=
  by decide +kernel

theorem t1586 : nodeE 8 [5, 1814, 706252, 296976248] [3, 1346, 608836, 277730216] [3, 3, 4, 2, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1588 : nodeE 8 [5, 1848, 725904, 305505216] [4, 1618, 682820, 297853864] [1, 4, 4, 2, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1592 : nodeE 8 [4, 1544, 636376, 280373840] [3, 1346, 608836, 277730216] [2, 4, 2, 3, 0, 2, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
