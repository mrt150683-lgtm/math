import Order7Split
import Order7Run.M0056

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1365 : nodeE 8 [5, 2038, 863540, 380681224] [4, 1772, 799888, 366778160] [2, 3, 1, 4, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1367 : nodeE 7 [6, 2344, 957176, 409333840] [4, 1772, 799888, 366778160] [4, 1, 4, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1369 : nodeE 8 [4, 1732, 769904, 352028608] [4, 1736, 776560, 355429088] [2, 1, 2, 4, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1371 : nodeE 9 [4, 1732, 769904, 352028608] [5, 1942, 814508, 360724120] [1, 1, 2, 2, 4, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1373 : nodeE 8 [4, 1732, 769904, 352028608] [5, 1974, 830892, 367023768] [0, 2, 2, 4, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1376 : nodeE 8 [5, 2074, 886868, 392030296] [6, 2314, 944180, 404205352] [1, 0, 3, 4, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1381 : nodeE 8 [6, 2346, 961740, 413679528] [5, 2082, 901308, 401772120] [1, 4, 3, 1, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1383 : nodeE 7 [5, 2040, 868104, 385026912] [4, 1810, 827324, 381648472] [3, 3, 1, 4, 0, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
