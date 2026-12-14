import Order7Split
import Order7Run.M0037

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t928 : nodeE 6 [2, 848, 373000, 169555904] [2, 842, 357844, 153483128] [3, 1, 2, 1, 3, 2] = true :=
  by decide +kernel

theorem t930 : nodeE 8 [2, 778, 330020, 149677864] [3, 1146, 447372, 178614504] [3, 2, 0, 2, 2, 1, 3, 2] = true :=
  by decide +kernel

theorem t935 : nodeE 7 [3, 1232, 526072, 232294832] [5, 1906, 736172, 288358504] [3, 0, 0, 3, 1, 3, 2] = true :=
  by decide +kernel

theorem t937 : nodeE 6 [2, 926, 432436, 203642216] [4, 1564, 619208, 248356816] [1, 0, 3, 1, 3, 2] = true :=
  by decide +kernel

theorem t941 : nodeE 8 [5, 1768, 657584, 258333856] [4, 1600, 641600, 257920000] [3, 3, 4, 0, 0, 2, 3, 2] = true :=
  by decide +kernel

theorem t943 : nodeE 8 [5, 1802, 677236, 266862824] [5, 1872, 715584, 278043648] [1, 4, 4, 0, 0, 2, 3, 2] = true :=
  by decide +kernel

theorem t947 : nodeE 8 [3, 1118, 443308, 186859448] [3, 1220, 497200, 203048000] [2, 4, 2, 1, 0, 2, 3, 2] = true :=
  by decide +kernel

theorem t950 : nodeE 8 [3, 1120, 446984, 189679552] [3, 1220, 497200, 203048000] [3, 2, 3, 1, 0, 2, 3, 2] = true :=
  by decide +kernel

theorem t952 : nodeE 7 [3, 1154, 466636, 198208520] [3, 1220, 497200, 203048000] [3, 3, 1, 0, 2, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
