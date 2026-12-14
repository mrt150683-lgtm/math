import Order7Split
import Order7Run.M0071

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1710 : nodeE 8 [6, 2232, 878088, 366718560] [4, 1764, 779688, 345398256] [3, 3, 3, 4, 0, 0, 2, 3] = true :=
  by decide +kernel

theorem t1712 : nodeE 8 [6, 2266, 897740, 375247528] [5, 2036, 853672, 365521904] [1, 4, 3, 4, 0, 0, 2, 3] = true :=
  by decide +kernel

theorem t1715 : nodeE 8 [6, 2268, 901416, 378067632] [5, 2070, 873324, 374050872] [3, 1, 4, 4, 0, 0, 2, 3] = true :=
  by decide +kernel

theorem t1717 : nodeE 8 [5, 1996, 827432, 357943984] [5, 2036, 853672, 365521904] [1, 2, 4, 4, 0, 0, 2, 3] = true :=
  by decide +kernel

theorem t1722 : nodeE 8 [5, 1778, 682924, 285627176] [3, 1344, 603288, 271310256] [3, 4, 3, 2, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1725 : nodeE 8 [4, 1508, 612616, 268323632] [3, 1344, 603288, 271310256] [3, 2, 4, 2, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1727 : nodeE 9 [4, 1542, 632268, 276852600] [3, 1344, 603288, 271310256] [2, 2, 3, 4, 2, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1729 : nodeE 8 [4, 1542, 632268, 276852600] [4, 1616, 677272, 291433904] [1, 3, 4, 2, 1, 0, 2, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
