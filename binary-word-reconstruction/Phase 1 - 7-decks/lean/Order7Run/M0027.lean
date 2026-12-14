import Order7Split
import Order7Run.M0024

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t635 : nodeE 8 [3, 1146, 447372, 178614504] [3, 1146, 446436, 176828616] [2, 1, 4, 2, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t636 : nodeE 8 [3, 1146, 447372, 178614504] [4, 1418, 520420, 196952264] [1, 1, 4, 2, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t640 : nodeE 8 [4, 1420, 525464, 202259392] [3, 1182, 469764, 188177688] [3, 3, 1, 3, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t641 : nodeE 8 [3, 1148, 451480, 182135744] [3, 1182, 469764, 188177688] [2, 3, 1, 3, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t643 : nodeE 8 [4, 1454, 545116, 210788360] [5, 1726, 617732, 228424984] [0, 4, 1, 3, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t646 : nodeE 9 [3, 1114, 431828, 173606776] [3, 1146, 446436, 176828616] [2, 3, 1, 2, 3, 0, 3, 2, 2] = true :=
  by decide +kernel

theorem t648 : nodeE 8 [2, 842, 357844, 153483128] [3, 1146, 446436, 176828616] [2, 1, 2, 3, 0, 3, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
