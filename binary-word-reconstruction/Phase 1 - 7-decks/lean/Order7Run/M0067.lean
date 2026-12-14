import Order7Split
import Order7Run.M0064

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1548 : nodeE 8 [4, 1584, 668376, 299589840] [4, 1620, 687864, 303160992] [1, 4, 2, 1, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1551 : nodeE 8 [3, 1314, 598068, 282286296] [4, 1654, 707516, 311689960] [2, 1, 3, 1, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1553 : nodeE 8 [3, 1314, 598068, 282286296] [4, 1620, 687864, 303160992] [1, 2, 3, 1, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1557 : nodeE 9 [5, 1822, 722708, 311184520] [4, 1652, 703408, 308168720] [2, 4, 3, 0, 2, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1560 : nodeE 8 [4, 1584, 668376, 299589840] [4, 1652, 703408, 308168720] [2, 4, 0, 2, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1563 : nodeE 9 [3, 1212, 538704, 256108608] [3, 1310, 586444, 268167032] [3, 2, 2, 1, 2, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1565 : nodeE 9 [3, 1244, 555088, 262408256] [3, 1310, 586444, 268167032] [2, 3, 2, 1, 2, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1568 : nodeE 7 [3, 1278, 574740, 270937224] [3, 1310, 586444, 268167032] [3, 1, 2, 3, 1, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
