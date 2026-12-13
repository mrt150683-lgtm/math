import Order7Split
import Order7Run.M0076

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1825 : nodeE 7 [3, 1200, 515304, 236850912] [4, 1642, 678644, 282443128] [3, 3, 0, 1, 1, 2, 3] = true :=
  by decide +kernel

theorem t1827 : nodeE 6 [3, 1236, 538632, 248199984] [4, 1642, 678644, 282443128] [4, 0, 1, 1, 2, 3] = true :=
  by decide +kernel

theorem t1829 : nodeE 7 [3, 1164, 491976, 225501840] [4, 1604, 651208, 267572816] [4, 1, 1, 1, 1, 2, 3] = true :=
  by decide +kernel

theorem t1831 : nodeE 7 [1, 552, 304704, 168196608] [3, 1262, 534244, 227571128] [2, 2, 1, 1, 1, 2, 3] = true :=
  by decide +kernel

theorem t1837 : nodeE 6 [4, 1742, 794668, 377754200] [6, 2524, 1068488, 455142256] [4, 0, 0, 0, 3, 3] = true :=
  by decide +kernel

theorem t1839 : nodeE 5 [2, 1058, 560740, 297750824] [5, 2144, 924088, 400270256] [1, 0, 0, 3, 3] = true :=
  by decide +kernel

theorem t1844 : nodeE 8 [7, 2854, 1225772, 554793208] [5, 2356, 1115360, 530418688] [2, 3, 4, 4, 1, 0, 0, 4] = true :=
  by decide +kernel

theorem t1846 : nodeE 7 [8, 3160, 1319408, 583445824] [5, 2356, 1115360, 530418688] [4, 4, 4, 1, 0, 0, 4] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
