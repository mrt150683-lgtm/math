import Order7Split
import Order7Run.M0061

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1474 : nodeE 8 [4, 1508, 612616, 268323632] [3, 1274, 563116, 256817960] [3, 1, 4, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1476 : nodeE 9 [4, 1476, 596232, 262023984] [4, 1512, 617448, 268412640] [3, 0, 2, 4, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1478 : nodeE 11 [3, 1236, 538632, 248199984] [3, 1240, 543464, 248288992] [2, 2, 2, 1, 2, 4, 2, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1485 : nodeE 9 [5, 1750, 674324, 285668872] [3, 1310, 586444, 268167032] [3, 3, 3, 1, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1487 : nodeE 9 [5, 1782, 690708, 291968520] [5, 1790, 701644, 295815032] [0, 4, 3, 1, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1490 : nodeE 9 [4, 1544, 636376, 280373840] [4, 1550, 644044, 281991032] [1, 2, 4, 1, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1494 : nodeE 8 [3, 1204, 523088, 243192256] [3, 1274, 563116, 256817960] [3, 1, 2, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1496 : nodeE 12 [3, 1142, 493204, 232329608] [3, 1150, 502604, 234193912] [2, 1, 3, 2, 2, 2, 2, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
