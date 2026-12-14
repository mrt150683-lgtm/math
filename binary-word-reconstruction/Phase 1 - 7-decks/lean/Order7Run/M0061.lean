import Order7Split
import Order7Run.M0058

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1407 : nodeE 8 [5, 2078, 895540, 399897224] [5, 2114, 916852, 406779848] [2, 3, 0, 3, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1408 : nodeE 8 [6, 2350, 969524, 420020872] [5, 2114, 916852, 406779848] [3, 3, 0, 3, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1410 : nodeE 8 [6, 2384, 989176, 428549840] [7, 2658, 1064820, 447027144] [0, 4, 0, 3, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1413 : nodeE 8 [5, 2044, 875888, 391368256] [5, 2078, 893524, 395430776] [3, 1, 1, 3, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1415 : nodeE 8 [4, 1772, 801904, 371244608] [5, 2044, 873872, 386901808] [1, 2, 1, 3, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1419 : nodeE 7 [5, 2152, 946304, 426116608] [7, 2726, 1104124, 464085080] [0, 0, 4, 4, 0, 1, 3] = true :=
  by decide +kernel

theorem t1424 : nodeE 8 [5, 1922, 776668, 331724600] [3, 1388, 645880, 302253344] [2, 3, 4, 3, 1, 1, 1, 3] = true :=
  by decide +kernel

theorem t1426 : nodeE 7 [6, 2228, 870304, 360377216] [3, 1388, 645880, 302253344] [4, 4, 3, 1, 1, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
