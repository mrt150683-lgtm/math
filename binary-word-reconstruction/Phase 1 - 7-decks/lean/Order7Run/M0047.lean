import Order7Split
import Order7Run.M0044

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1099 : nodeE 10 [3, 1314, 598068, 282286296] [4, 1492, 627272, 286756432] [2, 0, 2, 2, 3, 2, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1104 : nodeE 8 [4, 1656, 715032, 322287984] [5, 1896, 773328, 336537312] [1, 0, 4, 2, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1108 : nodeE 8 [6, 2202, 867108, 366056520] [4, 1696, 746000, 339111808] [4, 3, 0, 3, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1110 : nodeE 8 [5, 1964, 812776, 354461840] [4, 1696, 746000, 339111808] [2, 4, 0, 3, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1113 : nodeE 9 [4, 1592, 683104, 310980608] [3, 1354, 629036, 299110120] [3, 2, 2, 1, 3, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1115 : nodeE 9 [4, 1624, 699488, 317280256] [5, 1834, 744236, 326758120] [0, 3, 2, 1, 3, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1118 : nodeE 8 [4, 1658, 719140, 325809224] [4, 1626, 703020, 319233768] [1, 3, 1, 3, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1120 : nodeE 7 [3, 1352, 625504, 297156608] [4, 1660, 722672, 327762736] [1, 1, 3, 3, 2, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
