import Order7Split
import Order7Run.M0000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t71 : nodeE 8 [3, 1220, 497200, 203048000] [3, 1120, 446984, 189679552] [1, 2, 1, 3, 4, 2, 1, 2] = true :=
  by decide +kernel

theorem t73 : nodeE 7 [3, 1220, 497200, 203048000] [3, 1154, 466636, 198208520] [1, 1, 3, 4, 2, 1, 2] = true :=
  by decide +kernel

theorem t75 : nodeE 8 [3, 1220, 497200, 203048000] [3, 1118, 443308, 186859448] [2, 0, 2, 3, 4, 2, 1, 2] = true :=
  by decide +kernel

theorem t79 : nodeE 8 [5, 1872, 715584, 278043648] [5, 1802, 677236, 266862824] [3, 0, 0, 4, 4, 2, 1, 2] = true :=
  by decide +kernel

theorem t81 : nodeE 8 [4, 1600, 641600, 257920000] [5, 1768, 657584, 258333856] [1, 1, 0, 4, 4, 2, 1, 2] = true :=
  by decide +kernel

theorem t87 : nodeE 7 [5, 1906, 736172, 288358504] [3, 1232, 526072, 232294832] [1, 4, 4, 1, 3, 1, 2] = true :=
  by decide +kernel

theorem t89 : nodeE 6 [4, 1564, 619208, 248356816] [2, 926, 432436, 203642216] [3, 4, 1, 3, 1, 2] = true :=
  by decide +kernel

theorem t92 : nodeE 8 [3, 1146, 447372, 178614504] [2, 778, 330020, 149677864] [1, 2, 4, 2, 2, 3, 1, 2] = true :=
  by decide +kernel

theorem t96 : nodeE 8 [2, 842, 357844, 153483128] [1, 506, 256036, 129554216] [2, 2, 2, 3, 2, 3, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
