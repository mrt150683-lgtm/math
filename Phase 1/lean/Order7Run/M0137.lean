import Order7Split
import Order7Run.M0067
import Order7Run.M0068
import Order7Run.M0069
import Order7Run.M0134

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1566 : nodeE 8 [3, 1244, 555088, 262408256] [3, 1310, 586444, 268167032] [3, 2, 1, 2, 3, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([3, 1244, 555088, 262408256], [3, 1310, 586444, 268167032], [2, 3, 2, 1, 2, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1565, trivial⟩

theorem t1571 : nodeE 6 [2, 972, 481104, 242284608] [2, 968, 469480, 228165344] [2, 2, 3, 1, 1, 3] = true :=
  nodeE_split 6 (by decide) [([2, 972, 481104, 242284608], [4, 1580, 656752, 285470576], [0, 2, 2, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1570, trivial⟩

theorem t1575 : nodeE 7 [4, 1698, 751140, 345025224] [5, 2070, 875244, 377911032] [3, 1, 0, 4, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1970, 825124, 365148872], [5, 2070, 875244, 377911032], [3, 3, 1, 0, 4, 1, 1, 3])]
    (by decide +kernel) ⟨t1574, trivial⟩

theorem t1579 : nodeE 6 [3, 1392, 657504, 316372608] [4, 1728, 758280, 337909344] [2, 0, 4, 1, 1, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1392, 657504, 316372608], [5, 2034, 851916, 366561960], [1, 2, 0, 4, 1, 1, 3])]
    (by decide +kernel) ⟨t1578, trivial⟩

theorem t1583 : nodeE 5 [3, 1392, 657504, 316372608] [3, 1348, 613880, 283037344] [1, 4, 1, 1, 3] = true :=
  nodeE_split 5 (by decide) [([3, 1392, 657504, 316372608], [5, 2032, 847808, 363040720], [0, 1, 4, 1, 1, 3])]
    (by decide +kernel) ⟨t1582, trivial⟩

theorem t1587 : nodeE 7 [4, 1542, 632268, 276852600] [3, 1346, 608836, 277730216] [3, 4, 2, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1814, 706252, 296976248], [3, 1346, 608836, 277730216], [3, 3, 4, 2, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1586, trivial⟩

theorem t1589 : nodeE 7 [5, 1848, 725904, 305505216] [3, 1346, 608836, 277730216] [4, 4, 2, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1848, 725904, 305505216], [4, 1618, 682820, 297853864], [1, 4, 4, 2, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1588, trivial⟩

theorem t1593 : nodeE 7 [4, 1544, 636376, 280373840] [3, 1346, 608836, 277730216] [4, 2, 3, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1544, 636376, 280373840], [3, 1346, 608836, 277730216], [2, 4, 2, 3, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1592, trivial⟩

theorem t1596 : nodeE 8 [4, 1546, 640052, 283193944] [3, 1346, 608836, 277730216] [3, 2, 3, 3, 0, 2, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1546, 640052, 283193944], [3, 1346, 608836, 277730216], [2, 3, 2, 3, 3, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1595, trivial⟩

end SevenDeck.Order7.Run
