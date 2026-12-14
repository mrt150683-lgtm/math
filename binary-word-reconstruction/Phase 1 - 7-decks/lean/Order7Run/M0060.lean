import Order7Split
import Order7Run.M0057

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1385 : nodeE 8 [5, 2076, 891432, 396375984] [4, 1810, 827324, 381648472] [2, 2, 4, 1, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1387 : nodeE 7 [6, 2382, 985068, 425028600] [4, 1810, 827324, 381648472] [3, 4, 1, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1390 : nodeE 8 [6, 2276, 918760, 393801488] [4, 1772, 799888, 366778160] [3, 4, 1, 2, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1393 : nodeE 8 [4, 1664, 731488, 336496256] [3, 1430, 682924, 326776472] [3, 2, 2, 2, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1395 : nodeE 9 [4, 1698, 751140, 345025224] [4, 1702, 756908, 346900120] [2, 1, 3, 2, 2, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1397 : nodeE 9 [4, 1698, 751140, 345025224] [5, 1910, 798124, 354424472] [0, 2, 3, 2, 2, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1401 : nodeE 8 [6, 2278, 922436, 396621592] [5, 2042, 870196, 384081704] [4, 0, 3, 2, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1403 : nodeE 8 [4, 1734, 774468, 356374296] [5, 2008, 850544, 375552736] [1, 1, 3, 2, 4, 0, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
