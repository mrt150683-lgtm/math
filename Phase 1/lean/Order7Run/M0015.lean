import Order7Split
import Order7Run.M0012

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t365 : nodeE 8 [4, 1524, 586728, 228179376] [3, 1222, 502244, 208355128] [2, 2, 4, 0, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t367 : nodeE 7 [5, 1830, 680364, 256831992] [3, 1222, 502244, 208355128] [3, 4, 0, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t370 : nodeE 7 [4, 1452, 540072, 205481232] [3, 1184, 474808, 193484816] [4, 1, 1, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t372 : nodeE 8 [3, 1112, 426784, 168299648] [2, 842, 357844, 153483128] [3, 2, 2, 1, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t374 : nodeE 9 [3, 1146, 446436, 176828616] [3, 1114, 431828, 173606776] [2, 1, 3, 2, 1, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t376 : nodeE 8 [3, 1146, 446436, 176828616] [2, 842, 357844, 153483128] [2, 3, 2, 1, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t379 : nodeE 8 [5, 1726, 617732, 228424984] [4, 1454, 545116, 210788360] [4, 0, 3, 1, 4, 1, 2, 2] = true :=
  by decide +kernel

theorem t381 : nodeE 8 [3, 1182, 469764, 188177688] [4, 1420, 525464, 202259392] [1, 1, 3, 1, 4, 1, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
