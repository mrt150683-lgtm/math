import Order7Split
import Order7Run.M0066

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1595 : nodeE 9 [4, 1546, 640052, 283193944] [3, 1346, 608836, 277730216] [2, 3, 2, 3, 3, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1597 : nodeE 8 [5, 1818, 714036, 303317592] [3, 1346, 608836, 277730216] [4, 2, 3, 3, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1599 : nodeE 8 [4, 1580, 659704, 291722912] [4, 1618, 682820, 297853864] [1, 3, 3, 3, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1602 : nodeE 8 [6, 2160, 831000, 343319280] [5, 1958, 796108, 335035448] [4, 0, 4, 3, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1604 : nodeE 8 [4, 1616, 683032, 303071984] [4, 1652, 702472, 306382832] [2, 1, 4, 3, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1608 : nodeE 8 [7, 2468, 928744, 375493136] [5, 2030, 842764, 357733592] [4, 4, 0, 4, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1611 : nodeE 8 [5, 1856, 741472, 318187904] [4, 1688, 725800, 317731904] [4, 2, 1, 4, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1613 : nodeE 8 [4, 1618, 687140, 306593224] [4, 1688, 725800, 317731904] [2, 3, 1, 4, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1615 : nodeE 8 [5, 1924, 780776, 335245840] [6, 2232, 873768, 357979200] [0, 4, 1, 4, 0, 2, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
