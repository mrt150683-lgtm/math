import Order7Split
import Order7Run.M0041

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1030 : nodeE 7 [6, 2416, 1003832, 432031984] [4, 1780, 819152, 386372176] [1, 4, 4, 3, 1, 0, 3] = true :=
  by decide +kernel

theorem t1034 : nodeE 7 [5, 2076, 891432, 396375984] [3, 1474, 725516, 357719560] [2, 4, 2, 4, 1, 0, 3] = true :=
  by decide +kernel

theorem t1037 : nodeE 7 [5, 2078, 895540, 399897224] [3, 1474, 725516, 357719560] [3, 2, 3, 4, 1, 0, 3] = true :=
  by decide +kernel

theorem t1039 : nodeE 8 [5, 2114, 918868, 411246296] [4, 1780, 819152, 386372176] [2, 1, 3, 3, 4, 1, 0, 3] = true :=
  by decide +kernel

theorem t1041 : nodeE 7 [5, 2114, 918868, 411246296] [3, 1474, 725516, 357719560] [2, 3, 3, 4, 1, 0, 3] = true :=
  by decide +kernel

theorem t1043 : nodeE 8 [6, 2456, 1035832, 451247984] [7, 2630, 1060756, 455272088] [0, 0, 4, 3, 4, 1, 0, 3] = true :=
  by decide +kernel

theorem t1047 : nodeE 7 [7, 2764, 1133576, 483421840] [5, 2158, 959444, 437722936] [4, 0, 4, 4, 1, 0, 3] = true :=
  by decide +kernel

theorem t1048 : nodeE 7 [6, 2458, 1039940, 454769224] [5, 2158, 959444, 437722936] [3, 0, 4, 4, 1, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
