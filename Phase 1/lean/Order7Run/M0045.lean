import Order7Split
import Order7Run.M0042

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1050 : nodeE 8 [6, 2424, 1020288, 446240256] [5, 2122, 936116, 426373864] [3, 1, 1, 4, 4, 1, 0, 3] = true :=
  by decide +kernel

theorem t1052 : nodeE 8 [5, 2152, 946304, 426116608] [5, 2088, 916464, 417844896] [1, 2, 1, 4, 4, 1, 0, 3] = true :=
  by decide +kernel

theorem t1055 : nodeE 8 [5, 2152, 946304, 426116608] [6, 2358, 986772, 435148440] [1, 0, 2, 4, 4, 1, 0, 3] = true :=
  by decide +kernel

theorem t1061 : nodeE 7 [5, 1886, 753340, 320375528] [2, 1012, 512072, 259108432] [4, 3, 3, 2, 2, 0, 3] = true :=
  by decide +kernel

theorem t1063 : nodeE 8 [4, 1616, 683032, 303071984] [3, 1284, 586056, 279232080] [1, 2, 4, 3, 2, 2, 0, 3] = true :=
  by decide +kernel

theorem t1065 : nodeE 7 [4, 1616, 683032, 303071984] [3, 1318, 605708, 287761048] [1, 4, 3, 2, 2, 0, 3] = true :=
  by decide +kernel

theorem t1068 : nodeE 8 [5, 1924, 780776, 335245840] [4, 1626, 703020, 319233768] [1, 4, 1, 4, 2, 2, 0, 3] = true :=
  by decide +kernel

theorem t1071 : nodeE 9 [3, 1312, 593504, 277940608] [3, 1252, 569672, 272932432] [1, 2, 2, 2, 4, 2, 2, 0, 3] = true :=
  by decide +kernel

theorem t1074 : nodeE 8 [4, 1618, 687140, 306593224] [4, 1556, 660040, 299355728] [0, 3, 2, 4, 2, 2, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
