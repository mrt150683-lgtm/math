import Order7Split
import Order7Run.M0055

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1338 : nodeE 7 [4, 1782, 825228, 394071480] [6, 2456, 1034800, 448855808] [3, 0, 0, 2, 4, 0, 3] = true :=
  by decide +kernel

theorem t1344 : nodeE 7 [6, 2302, 921068, 386596600] [3, 1430, 682924, 326776472] [3, 4, 4, 2, 0, 1, 3] = true :=
  by decide +kernel

theorem t1348 : nodeE 7 [6, 2268, 902304, 379593216] [3, 1430, 682924, 326776472] [4, 4, 2, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1351 : nodeE 7 [5, 1964, 812776, 354461840] [3, 1430, 682924, 326776472] [4, 2, 3, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1353 : nodeE 8 [4, 1694, 742468, 337158296] [3, 1430, 682924, 326776472] [2, 2, 3, 3, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1355 : nodeE 9 [5, 2000, 836104, 365810912] [5, 1942, 814508, 360724120] [1, 1, 3, 3, 3, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1359 : nodeE 8 [6, 2308, 933416, 397283632] [5, 2042, 870196, 384081704] [3, 0, 4, 3, 3, 0, 1, 3] = true :=
  by decide +kernel

theorem t1361 : nodeE 8 [5, 2036, 859432, 377159984] [5, 2008, 850544, 375552736] [1, 1, 4, 3, 3, 0, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
