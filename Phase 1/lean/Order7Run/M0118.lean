import Order7Split
import Order7Run.M0042
import Order7Run.M0043
import Order7Run.M0115

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t983 : nodeE 7 [5, 1966, 816308, 356415352] [4, 1764, 779688, 345398256] [4, 3, 2, 0, 0, 4, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1966, 816308, 356415352], [5, 2036, 853672, 365521904], [1, 4, 3, 2, 0, 0, 4, 2])]
    (by decide +kernel) ⟨t982, trivial⟩

theorem t986 : nodeE 7 [4, 1696, 746000, 339111808] [5, 2070, 873324, 374050872] [1, 4, 2, 0, 0, 4, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1968, 819984, 359235456], [5, 2070, 873324, 374050872], [3, 1, 4, 2, 0, 0, 4, 2])]
    (by decide +kernel) ⟨t985, trivial⟩

theorem t991 : nodeE 7 [5, 2004, 843744, 371285664] [5, 2106, 896652, 385399944] [4, 1, 3, 0, 0, 4, 2] = true :=
  nodeE_split 7 (by decide) [([5, 2004, 843744, 371285664], [5, 2106, 896652, 385399944], [2, 4, 1, 3, 0, 0, 4, 2])]
    (by decide +kernel) ⟨t990, trivial⟩

theorem t995 : nodeE 6 [3, 1392, 656472, 313980432] [4, 1764, 779688, 345398256] [2, 3, 0, 0, 4, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1698, 750108, 342633048], [4, 1764, 779688, 345398256], [3, 2, 3, 0, 0, 4, 2]), ([3, 1392, 656472, 313980432], [4, 1764, 779688, 345398256], [2, 2, 3, 0, 0, 4, 2])]
    (by decide +kernel) ⟨t993, t994, trivial⟩

theorem t999 : nodeE 6 [4, 1772, 800872, 368852432] [6, 2448, 1013616, 425401632] [0, 4, 0, 0, 4, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1772, 800872, 368852432], [6, 2448, 1013616, 425401632], [2, 0, 4, 0, 0, 4, 2])]
    (by decide +kernel) ⟨t998, trivial⟩

theorem t1003 : nodeE 7 [5, 1966, 816308, 356415352] [5, 2104, 892088, 381054256] [4, 3, 0, 1, 0, 4, 2] = true :=
  nodeE_split 7 (by decide) [([7, 2510, 964276, 396662648], [5, 2104, 892088, 381054256], [4, 4, 3, 0, 1, 0, 4, 2])]
    (by decide +kernel) ⟨t1002, trivial⟩

theorem t1006 : nodeE 7 [5, 2002, 839636, 367764424] [5, 2104, 892088, 381054256] [3, 4, 0, 1, 0, 4, 2] = true :=
  nodeE_split 7 (by decide) [([5, 2002, 839636, 367764424], [5, 2104, 892088, 381054256], [2, 3, 4, 0, 1, 0, 4, 2])]
    (by decide +kernel) ⟨t1005, trivial⟩

theorem t1011 : nodeE 6 [2, 1012, 512072, 259108432] [4, 1724, 747688, 326182256] [2, 1, 1, 0, 4, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1318, 605708, 287761048], [4, 1724, 747688, 326182256], [3, 2, 1, 1, 0, 4, 2])]
    (by decide +kernel) ⟨t1010, trivial⟩

theorem t1013 : nodeE 6 [3, 1354, 629036, 299110120] [4, 1724, 747688, 326182256] [3, 1, 1, 0, 4, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1354, 629036, 299110120], [5, 2030, 841324, 354834872], [1, 3, 1, 1, 0, 4, 2])]
    (by decide +kernel) ⟨t1012, trivial⟩

theorem t1016 : nodeE 6 [2, 1012, 512072, 259108432] [5, 2028, 837216, 351313632] [0, 2, 1, 0, 4, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1624, 699344, 316413664], [5, 2028, 837216, 351313632], [4, 0, 2, 1, 0, 4, 2])]
    (by decide +kernel) ⟨t1015, trivial⟩

end SevenDeck.Order7.Run
