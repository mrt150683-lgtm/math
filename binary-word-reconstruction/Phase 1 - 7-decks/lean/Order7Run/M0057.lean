import Order7Split
import Order7Run.M0054

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1320 : nodeE 7 [4, 1818, 848556, 405420552] [5, 2192, 977272, 442940432] [2, 3, 0, 1, 4, 0, 3] = true :=
  by decide +kernel

theorem t1322 : nodeE 7 [5, 2160, 965520, 445422240] [7, 2804, 1164544, 500245664] [0, 4, 0, 1, 4, 0, 3] = true :=
  by decide +kernel

theorem t1323 : nodeE 7 [5, 2160, 965520, 445422240] [6, 2498, 1070908, 471593048] [1, 4, 0, 1, 4, 0, 3] = true :=
  by decide +kernel

theorem t1326 : nodeE 8 [5, 2054, 899212, 414195128] [5, 2154, 949836, 428070120] [3, 3, 1, 1, 1, 4, 0, 3] = true :=
  by decide +kernel

theorem t1328 : nodeE 7 [5, 2088, 918864, 422724096] [5, 2154, 949836, 428070120] [4, 1, 1, 1, 4, 0, 3] = true :=
  by decide +kernel

theorem t1330 : nodeE 7 [3, 1476, 731592, 365418864] [5, 2118, 926508, 416721048] [1, 2, 1, 1, 4, 0, 3] = true :=
  by decide +kernel

theorem t1332 : nodeE 6 [4, 1818, 848556, 405420552] [4, 1812, 832872, 388068432] [3, 1, 1, 4, 0, 3] = true :=
  by decide +kernel

theorem t1334 : nodeE 7 [3, 1476, 731592, 365418864] [5, 2116, 922400, 413199808] [2, 0, 2, 1, 4, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
