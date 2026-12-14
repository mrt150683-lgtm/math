import Order7Split

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t25 : nodeE 7 [6, 2448, 1013616, 425401632] [4, 1772, 800872, 368852432] [2, 4, 0, 4, 4, 0, 2] = true :=
  by decide +kernel

theorem t28 : nodeE 7 [4, 1764, 779688, 345398256] [4, 1698, 750108, 342633048] [1, 2, 1, 4, 4, 0, 2] = true :=
  by decide +kernel

theorem t29 : nodeE 7 [4, 1764, 779688, 345398256] [3, 1392, 656472, 313980432] [2, 2, 1, 4, 4, 0, 2] = true :=
  by decide +kernel

theorem t31 : nodeE 8 [5, 2106, 896652, 385399944] [5, 2004, 843744, 371285664] [2, 0, 3, 1, 4, 4, 0, 2] = true :=
  by decide +kernel

theorem t34 : nodeE 6 [4, 1764, 779688, 345398256] [4, 1734, 773436, 353982120] [1, 1, 4, 4, 0, 2] = true :=
  by decide +kernel

theorem t36 : nodeE 8 [5, 2070, 873324, 374050872] [5, 1968, 819984, 359235456] [1, 3, 0, 2, 4, 4, 0, 2] = true :=
  by decide +kernel

theorem t38 : nodeE 7 [4, 1764, 779688, 345398256] [4, 1696, 746000, 339111808] [2, 0, 2, 4, 4, 0, 2] = true :=
  by decide +kernel

theorem t40 : nodeE 8 [5, 2036, 853672, 365521904] [5, 1966, 816308, 356415352] [3, 0, 1, 2, 4, 4, 0, 2] = true :=
  by decide +kernel

theorem t42 : nodeE 8 [4, 1764, 779688, 345398256] [5, 1932, 796656, 347886384] [1, 1, 1, 2, 4, 4, 0, 2] = true :=
  by decide +kernel

theorem t46 : nodeE 8 [5, 2144, 924088, 400270256] [7, 2580, 1007256, 416540688] [1, 0, 0, 3, 4, 4, 0, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
