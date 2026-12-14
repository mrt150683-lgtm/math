import Order7Split
import Order7Run.M0047
import Order7Run.M0048
import Order7Run.M0119

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1114 : nodeE 8 [3, 1352, 625504, 297156608] [3, 1354, 629036, 299110120] [2, 2, 1, 3, 3, 2, 0, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1592, 683104, 310980608], [3, 1354, 629036, 299110120], [3, 2, 2, 1, 3, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1113, trivial⟩

theorem t1116 : nodeE 8 [4, 1624, 699488, 317280256] [3, 1354, 629036, 299110120] [3, 2, 1, 3, 3, 2, 0, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1624, 699488, 317280256], [5, 1834, 744236, 326758120], [0, 3, 2, 1, 3, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1115, trivial⟩

theorem t1119 : nodeE 7 [4, 1658, 719140, 325809224] [3, 1354, 629036, 299110120] [3, 1, 3, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1658, 719140, 325809224], [4, 1626, 703020, 319233768], [1, 3, 1, 3, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1118, trivial⟩

theorem t1123 : nodeE 7 [3, 1352, 625504, 297156608] [4, 1624, 699344, 316413664] [0, 2, 3, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1624, 699488, 317280256], [4, 1624, 699344, 316413664], [3, 0, 2, 3, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1122, trivial⟩

theorem t1125 : nodeE 7 [3, 1352, 625504, 297156608] [3, 1318, 605708, 287761048] [1, 2, 3, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1352, 625504, 297156608], [4, 1590, 679692, 307884696], [1, 1, 2, 3, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1124, trivial⟩

theorem t1129 : nodeE 7 [4, 1732, 769904, 352028608] [5, 2002, 839636, 367764424] [1, 0, 4, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1732, 769904, 352028608], [5, 2002, 839636, 367764424], [2, 1, 0, 4, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1128, trivial⟩

theorem t1135 : nodeE 7 [4, 1734, 774468, 356374296] [4, 1772, 800872, 368852432] [2, 3, 0, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2278, 922436, 396621592], [4, 1772, 800872, 368852432], [4, 2, 3, 0, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1134, trivial⟩

theorem t1137 : nodeE 7 [5, 2040, 868104, 385026912] [4, 1772, 800872, 368852432] [3, 3, 0, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2040, 868104, 385026912], [4, 1772, 800872, 368852432], [2, 3, 3, 0, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1136, trivial⟩

end SevenDeck.Order7.Run
