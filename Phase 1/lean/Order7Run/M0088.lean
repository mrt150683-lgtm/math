import Order7Split
import Order7Run.M0000
import Order7Run.M0001
import Order7Run.M0085

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1 : nodeE 5 [5, 2062, 855044, 356531128] [2, 1012, 512072, 259108432] [4, 4, 3, 0, 2] = true :=
  nodeE_split 5 (by decide) [([5, 2062, 855044, 356531128], [2, 1012, 512072, 259108432], [2, 4, 4, 3, 0, 2])]
    (by decide +kernel) ⟨t0, trivial⟩

theorem t5 : nodeE 5 [4, 1684, 715688, 306966256] [2, 1012, 512072, 259108432] [4, 2, 4, 0, 2] = true :=
  nodeE_split 5 (by decide) [([5, 2026, 832652, 346967944], [2, 1012, 512072, 259108432], [3, 4, 2, 4, 0, 2])]
    (by decide +kernel) ⟨t4, trivial⟩

theorem t8 : nodeE 6 [5, 2028, 837216, 351313632] [2, 1012, 512072, 259108432] [4, 2, 3, 4, 0, 2] = true :=
  nodeE_split 6 (by decide) [([5, 2028, 837216, 351313632], [4, 1624, 699344, 316413664], [0, 4, 2, 3, 4, 0, 2])]
    (by decide +kernel) ⟨t7, trivial⟩

theorem t12 : nodeE 6 [4, 1724, 747688, 326182256] [3, 1354, 629036, 299110120] [1, 3, 3, 4, 0, 2] = true :=
  nodeE_split 6 (by decide) [([5, 2030, 841324, 354834872], [3, 1354, 629036, 299110120], [3, 1, 3, 3, 4, 0, 2])]
    (by decide +kernel) ⟨t11, trivial⟩

theorem t14 : nodeE 6 [4, 1724, 747688, 326182256] [2, 1012, 512072, 259108432] [2, 3, 3, 4, 0, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1724, 747688, 326182256], [3, 1318, 605708, 287761048], [1, 2, 3, 3, 4, 0, 2])]
    (by decide +kernel) ⟨t13, trivial⟩

theorem t17 : nodeE 7 [5, 2104, 892088, 381054256] [5, 2002, 839636, 367764424] [1, 0, 4, 3, 4, 0, 2] = true :=
  nodeE_split 7 (by decide) [([5, 2104, 892088, 381054256], [5, 2002, 839636, 367764424], [2, 1, 0, 4, 3, 4, 0, 2])]
    (by decide +kernel) ⟨t16, trivial⟩

theorem t21 : nodeE 7 [5, 2104, 892088, 381054256] [5, 1966, 816308, 356415352] [0, 1, 4, 3, 4, 0, 2] = true :=
  nodeE_split 7 (by decide) [([5, 2104, 892088, 381054256], [7, 2510, 964276, 396662648], [0, 0, 1, 4, 3, 4, 0, 2])]
    (by decide +kernel) ⟨t20, trivial⟩

theorem t26 : nodeE 6 [6, 2448, 1013616, 425401632] [4, 1772, 800872, 368852432] [4, 0, 4, 4, 0, 2] = true :=
  nodeE_split 6 (by decide) [([6, 2448, 1013616, 425401632], [4, 1772, 800872, 368852432], [2, 4, 0, 4, 4, 0, 2])]
    (by decide +kernel) ⟨t25, trivial⟩

theorem t30 : nodeE 6 [4, 1764, 779688, 345398256] [3, 1392, 656472, 313980432] [2, 1, 4, 4, 0, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1764, 779688, 345398256], [4, 1698, 750108, 342633048], [1, 2, 1, 4, 4, 0, 2]), ([4, 1764, 779688, 345398256], [3, 1392, 656472, 313980432], [2, 2, 1, 4, 4, 0, 2])]
    (by decide +kernel) ⟨t28, t29, trivial⟩

theorem t32 : nodeE 7 [5, 2106, 896652, 385399944] [5, 2004, 843744, 371285664] [0, 3, 1, 4, 4, 0, 2] = true :=
  nodeE_split 7 (by decide) [([5, 2106, 896652, 385399944], [5, 2004, 843744, 371285664], [2, 0, 3, 1, 4, 4, 0, 2])]
    (by decide +kernel) ⟨t31, trivial⟩

end SevenDeck.Order7.Run
