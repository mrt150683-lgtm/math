import Order7Split
import Order7Run.M0039

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t976 : nodeE 8 [7, 2580, 1007256, 416540688] [5, 2144, 924088, 400270256] [3, 4, 4, 1, 0, 0, 4, 2] = true :=
  by decide +kernel

theorem t980 : nodeE 8 [5, 1932, 796656, 347886384] [4, 1764, 779688, 345398256] [3, 3, 3, 2, 0, 0, 4, 2] = true :=
  by decide +kernel

theorem t982 : nodeE 8 [5, 1966, 816308, 356415352] [5, 2036, 853672, 365521904] [1, 4, 3, 2, 0, 0, 4, 2] = true :=
  by decide +kernel

theorem t985 : nodeE 8 [5, 1968, 819984, 359235456] [5, 2070, 873324, 374050872] [3, 1, 4, 2, 0, 0, 4, 2] = true :=
  by decide +kernel

theorem t987 : nodeE 7 [4, 1696, 746000, 339111808] [4, 1764, 779688, 345398256] [2, 4, 2, 0, 0, 4, 2] = true :=
  by decide +kernel

theorem t990 : nodeE 8 [5, 2004, 843744, 371285664] [5, 2106, 896652, 385399944] [2, 4, 1, 3, 0, 0, 4, 2] = true :=
  by decide +kernel

theorem t993 : nodeE 7 [4, 1698, 750108, 342633048] [4, 1764, 779688, 345398256] [3, 2, 3, 0, 0, 4, 2] = true :=
  by decide +kernel

theorem t994 : nodeE 7 [3, 1392, 656472, 313980432] [4, 1764, 779688, 345398256] [2, 2, 3, 0, 0, 4, 2] = true :=
  by decide +kernel

theorem t996 : nodeE 6 [4, 1734, 773436, 353982120] [4, 1764, 779688, 345398256] [3, 3, 0, 0, 4, 2] = true :=
  by decide +kernel

theorem t998 : nodeE 7 [4, 1772, 800872, 368852432] [6, 2448, 1013616, 425401632] [2, 0, 4, 0, 0, 4, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
