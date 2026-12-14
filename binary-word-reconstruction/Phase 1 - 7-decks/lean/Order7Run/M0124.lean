import Order7Split
import Order7Run.M0049
import Order7Run.M0050
import Order7Run.M0051
import Order7Run.M0121

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1165 : nodeE 7 [3, 1392, 657504, 316372608] [5, 1966, 816308, 356415352] [0, 1, 2, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1664, 731488, 336496256], [5, 1966, 816308, 356415352], [3, 0, 1, 2, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1164, trivial⟩

theorem t1171 : nodeE 7 [6, 2422, 1017548, 445206040] [4, 1852, 864872, 407284432] [3, 3, 4, 0, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2422, 1017548, 445206040], [5, 2124, 938856, 427408080], [1, 3, 3, 4, 0, 3, 0, 3])]
    (by decide +kernel) ⟨t1170, trivial⟩

theorem t1175 : nodeE 7 [6, 2458, 1040876, 456555112] [5, 2158, 958508, 435937048] [1, 4, 4, 0, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2458, 1040876, 456555112], [5, 2158, 958508, 435937048], [2, 1, 4, 4, 0, 3, 0, 3])]
    (by decide +kernel) ⟨t1174, trivial⟩

theorem t1181 : nodeE 6 [3, 1356, 635112, 306809424] [3, 1432, 688472, 333196432] [3, 2, 1, 3, 0, 3] = true :=
  nodeE_split 6 (by decide) [([5, 1968, 822384, 364114656], [3, 1432, 688472, 333196432], [4, 3, 2, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1180, trivial⟩

theorem t1183 : nodeE 7 [4, 1698, 752076, 346811112] [3, 1432, 688472, 333196432] [2, 4, 2, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1698, 752076, 346811112], [3, 1432, 688472, 333196432], [2, 2, 4, 2, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1182, trivial⟩

theorem t1185 : nodeE 7 [5, 2004, 845712, 375463728] [3, 1432, 688472, 333196432] [3, 4, 2, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2004, 845712, 375463728], [5, 1976, 836440, 373443728], [0, 3, 4, 2, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1184, trivial⟩

theorem t1189 : nodeE 6 [3, 1394, 662548, 321679736] [4, 1774, 805436, 373198120] [1, 3, 1, 3, 0, 3] = true :=
  nodeE_split 6 (by decide) [([5, 2006, 849820, 378984968], [4, 1774, 805436, 373198120], [4, 1, 3, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1188, trivial⟩

theorem t1191 : nodeE 7 [3, 1394, 662548, 321679736] [3, 1432, 688472, 333196432] [2, 2, 3, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1666, 736532, 341803384], [3, 1432, 688472, 333196432], [3, 2, 2, 3, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1190, trivial⟩

theorem t1193 : nodeE 7 [4, 1700, 756184, 350332352] [3, 1432, 688472, 333196432] [3, 2, 3, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1700, 756184, 350332352], [4, 1704, 762456, 353320080], [1, 3, 2, 3, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1192, trivial⟩

end SevenDeck.Order7.Run
