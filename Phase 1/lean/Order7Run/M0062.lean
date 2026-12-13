import Order7Split
import Order7Run.M0059

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1429 : nodeE 8 [5, 1890, 761124, 326716872] [3, 1388, 645880, 302253344] [3, 3, 2, 4, 1, 1, 1, 3] = true :=
  by decide +kernel

theorem t1431 : nodeE 8 [5, 1924, 780776, 335245840] [4, 1660, 719864, 322376992] [1, 4, 2, 4, 1, 1, 1, 3] = true :=
  by decide +kernel

theorem t1434 : nodeE 8 [5, 1926, 784452, 338065944] [4, 1694, 739516, 330905960] [3, 1, 3, 4, 1, 1, 1, 3] = true :=
  by decide +kernel

theorem t1436 : nodeE 9 [5, 1894, 768068, 331766296] [4, 1660, 719864, 322376992] [3, 1, 2, 3, 4, 1, 1, 1, 3] = true :=
  by decide +kernel

theorem t1438 : nodeE 10 [4, 1654, 710468, 317942296] [4, 1628, 703480, 316077344] [2, 1, 2, 2, 3, 4, 1, 1, 1, 3] = true :=
  by decide +kernel

theorem t1443 : nodeE 8 [5, 1996, 827432, 357943984] [5, 2000, 833152, 359558576] [2, 0, 4, 4, 1, 1, 1, 3] = true :=
  by decide +kernel

theorem t1445 : nodeE 8 [5, 1996, 827432, 357943984] [6, 2238, 887484, 371153256] [0, 1, 4, 4, 1, 1, 1, 3] = true :=
  by decide +kernel

theorem t1450 : nodeE 7 [5, 1848, 725904, 305505216] [3, 1348, 613880, 283037344] [4, 4, 1, 2, 1, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
