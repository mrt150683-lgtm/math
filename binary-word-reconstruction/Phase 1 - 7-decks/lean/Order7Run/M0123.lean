import Order7Split
import Order7Run.M0048
import Order7Run.M0049
import Order7Run.M0120

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1140 : nodeE 7 [5, 2076, 891432, 396375984] [5, 2078, 894508, 397505048] [1, 4, 0, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2076, 891432, 396375984], [5, 2078, 894508, 397505048], [2, 1, 4, 0, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1139, trivial⟩

theorem t1142 : nodeE 7 [5, 2076, 891432, 396375984] [4, 1772, 800872, 368852432] [2, 4, 0, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2076, 891432, 396375984], [6, 2316, 948840, 409099728], [0, 2, 4, 0, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1141, trivial⟩

theorem t1146 : nodeE 7 [4, 1698, 751140, 345025224] [4, 1734, 773436, 353982120] [3, 1, 1, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1970, 825124, 365148872], [4, 1734, 773436, 353982120], [3, 3, 1, 1, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1145, trivial⟩

theorem t1148 : nodeE 7 [5, 2004, 844776, 373677840] [4, 1734, 773436, 353982120] [4, 1, 1, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2004, 844776, 373677840], [5, 2006, 847420, 374105768], [1, 4, 1, 1, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1147, trivial⟩

theorem t1151 : nodeE 7 [3, 1392, 657504, 316372608] [4, 1698, 750108, 342633048] [1, 2, 1, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1664, 731488, 336496256], [4, 1698, 750108, 342633048], [3, 1, 2, 1, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1150, trivial⟩

theorem t1153 : nodeE 8 [3, 1392, 657504, 316372608] [3, 1392, 656472, 313980432] [2, 2, 2, 1, 4, 2, 0, 3] = true :=
  nodeE_split 8 (by decide) [([3, 1392, 657504, 316372608], [4, 1632, 714072, 327804432], [1, 2, 2, 2, 1, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1152, trivial⟩

theorem t1157 : nodeE 7 [4, 1734, 774468, 356374296] [5, 2004, 843744, 371285664] [0, 3, 1, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1734, 774468, 356374296], [5, 2004, 843744, 371285664], [2, 0, 3, 1, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1156, trivial⟩

theorem t1161 : nodeE 7 [3, 1392, 657504, 316372608] [4, 1696, 746000, 339111808] [2, 0, 2, 4, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1664, 731488, 336496256], [4, 1696, 746000, 339111808], [3, 2, 0, 2, 4, 2, 0, 3])]
    (by decide +kernel) ⟨t1160, trivial⟩

end SevenDeck.Order7.Run
