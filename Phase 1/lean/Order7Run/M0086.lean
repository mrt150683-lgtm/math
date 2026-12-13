import Order7Split
import Order7Run.M0083

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1989 : nodeE 7 [5, 2058, 913644, 433700136] [5, 2232, 1009272, 462156432] [4, 3, 1, 0, 2, 0, 4] = true :=
  by decide +kernel

theorem t1991 : nodeE 7 [4, 1788, 843336, 416396592] [5, 2232, 1009272, 462156432] [2, 4, 1, 0, 2, 0, 4] = true :=
  by decide +kernel

theorem t1994 : nodeE 6 [2, 1104, 609408, 336393216] [5, 2194, 981836, 447286120] [1, 2, 0, 2, 0, 4] = true :=
  by decide +kernel

theorem t1995 : nodeE 6 [2, 1104, 609408, 336393216] [4, 1852, 864872, 407284432] [2, 2, 0, 2, 0, 4] = true :=
  by decide +kernel

theorem t1997 : nodeE 5 [3, 1484, 753808, 391265216] [4, 1852, 864872, 407284432] [3, 0, 2, 0, 4] = true :=
  by decide +kernel

theorem t1999 : nodeE 6 [3, 1446, 726372, 376394904] [5, 2192, 977272, 442940432] [3, 0, 1, 2, 0, 4] = true :=
  by decide +kernel

theorem t2004 : nodeE 8 [6, 2366, 1010956, 465172856] [5, 2270, 1035724, 474952472] [3, 3, 4, 2, 0, 0, 1, 4] = true :=
  by decide +kernel

theorem t2008 : nodeE 7 [5, 2096, 941080, 448570448] [5, 2270, 1035724, 474952472] [4, 2, 3, 0, 0, 1, 4] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
