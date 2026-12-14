import Order7Split
import Order7Run.M0045

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1122 : nodeE 8 [4, 1624, 699488, 317280256] [4, 1624, 699344, 316413664] [3, 0, 2, 3, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1124 : nodeE 8 [3, 1352, 625504, 297156608] [4, 1590, 679692, 307884696] [1, 1, 2, 3, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1128 : nodeE 8 [4, 1732, 769904, 352028608] [5, 2002, 839636, 367764424] [2, 1, 0, 4, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1130 : nodeE 7 [4, 1732, 769904, 352028608] [6, 2308, 933272, 396417040] [0, 0, 4, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1134 : nodeE 8 [6, 2278, 922436, 396621592] [4, 1772, 800872, 368852432] [4, 2, 3, 0, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1136 : nodeE 8 [5, 2040, 868104, 385026912] [4, 1772, 800872, 368852432] [2, 3, 3, 0, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1139 : nodeE 8 [5, 2076, 891432, 396375984] [5, 2078, 894508, 397505048] [2, 1, 4, 0, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1141 : nodeE 8 [5, 2076, 891432, 396375984] [6, 2316, 948840, 409099728] [0, 2, 4, 0, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1145 : nodeE 8 [5, 1970, 825124, 365148872] [4, 1734, 773436, 353982120] [3, 3, 1, 1, 4, 2, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
