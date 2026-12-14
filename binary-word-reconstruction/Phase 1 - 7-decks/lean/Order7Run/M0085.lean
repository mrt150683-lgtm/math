import Order7Split
import Order7Run.M0082

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1964 : nodeE 7 [4, 1790, 847444, 419917832] [4, 1894, 901916, 431807560] [3, 2, 3, 1, 1, 0, 4] = true :=
  by decide +kernel

theorem t1966 : nodeE 7 [4, 1826, 870772, 431266904] [6, 2506, 1089188, 489112792] [0, 3, 3, 1, 1, 0, 4] = true :=
  by decide +kernel

theorem t1969 : nodeE 7 [5, 2170, 991844, 474789832] [6, 2578, 1135844, 511810936] [3, 0, 4, 1, 1, 0, 4] = true :=
  by decide +kernel

theorem t1973 : nodeE 8 [6, 2366, 1010956, 465172856] [5, 2234, 1014316, 467463560] [3, 3, 4, 0, 2, 1, 0, 4] = true :=
  by decide +kernel

theorem t1975 : nodeE 7 [6, 2400, 1030608, 473701824] [5, 2234, 1014316, 467463560] [4, 4, 0, 2, 1, 0, 4] = true :=
  by decide +kernel

theorem t1978 : nodeE 7 [3, 1410, 703044, 365045832] [4, 1854, 869916, 412591560] [3, 2, 1, 2, 1, 0, 4] = true :=
  by decide +kernel

theorem t1980 : nodeE 7 [3, 1446, 726372, 376394904] [4, 1854, 869916, 412591560] [2, 3, 1, 2, 1, 0, 4] = true :=
  by decide +kernel

theorem t1983 : nodeE 6 [2, 1104, 609408, 336393216] [5, 2158, 959444, 437722936] [0, 2, 2, 1, 0, 4] = true :=
  by decide +kernel

theorem t1986 : nodeE 5 [3, 1524, 785808, 410481216] [5, 2234, 1014316, 467463560] [0, 3, 1, 0, 4] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
