import Order7Split
import Order7Run.M0060
import Order7Run.M0061
import Order7Run.M0062
import Order7Run.M0129

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1404 : nodeE 7 [4, 1734, 774468, 356374296] [4, 1736, 776560, 355429088] [1, 3, 2, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1734, 774468, 356374296], [5, 2008, 850544, 375552736], [1, 1, 3, 2, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1403, trivial⟩

theorem t1409 : nodeE 7 [5, 2078, 895540, 399897224] [5, 2114, 916852, 406779848] [3, 0, 3, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2078, 895540, 399897224], [5, 2114, 916852, 406779848], [2, 3, 0, 3, 4, 0, 1, 3]), ([6, 2350, 969524, 420020872], [5, 2114, 916852, 406779848], [3, 3, 0, 3, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1407, t1408, trivial⟩

theorem t1411 : nodeE 7 [6, 2384, 989176, 428549840] [5, 2114, 916852, 406779848] [4, 0, 3, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2384, 989176, 428549840], [7, 2658, 1064820, 447027144], [0, 4, 0, 3, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1410, trivial⟩

theorem t1414 : nodeE 7 [4, 1772, 801904, 371244608] [5, 2078, 893524, 395430776] [1, 1, 3, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2044, 875888, 391368256], [5, 2078, 893524, 395430776], [3, 1, 1, 3, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1413, trivial⟩

theorem t1416 : nodeE 7 [4, 1772, 801904, 371244608] [4, 1772, 799888, 366778160] [2, 1, 3, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1772, 801904, 371244608], [5, 2044, 873872, 386901808], [1, 2, 1, 3, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1415, trivial⟩

theorem t1420 : nodeE 6 [5, 2152, 946304, 426116608] [5, 2114, 916852, 406779848] [0, 4, 4, 0, 1, 3] = true :=
  nodeE_split 6 (by decide) [([5, 2152, 946304, 426116608], [7, 2726, 1104124, 464085080], [0, 0, 4, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1419, trivial⟩

theorem t1425 : nodeE 7 [5, 1922, 776668, 331724600] [3, 1388, 645880, 302253344] [3, 4, 3, 1, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1922, 776668, 331724600], [3, 1388, 645880, 302253344], [2, 3, 4, 3, 1, 1, 1, 3])]
    (by decide +kernel) ⟨t1424, trivial⟩

theorem t1430 : nodeE 7 [4, 1618, 687140, 306593224] [3, 1388, 645880, 302253344] [3, 2, 4, 1, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1890, 761124, 326716872], [3, 1388, 645880, 302253344], [3, 3, 2, 4, 1, 1, 1, 3])]
    (by decide +kernel) ⟨t1429, trivial⟩

theorem t1432 : nodeE 7 [5, 1924, 780776, 335245840] [3, 1388, 645880, 302253344] [4, 2, 4, 1, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1924, 780776, 335245840], [4, 1660, 719864, 322376992], [1, 4, 2, 4, 1, 1, 1, 3])]
    (by decide +kernel) ⟨t1431, trivial⟩

theorem t1435 : nodeE 7 [4, 1654, 710468, 317942296] [4, 1694, 739516, 330905960] [1, 3, 4, 1, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1926, 784452, 338065944], [4, 1694, 739516, 330905960], [3, 1, 3, 4, 1, 1, 1, 3])]
    (by decide +kernel) ⟨t1434, trivial⟩

end SevenDeck.Order7.Run
