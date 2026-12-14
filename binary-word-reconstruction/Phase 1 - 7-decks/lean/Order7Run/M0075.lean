import Order7Split
import Order7Run.M0072

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1731 : nodeE 7 [5, 1848, 725904, 305505216] [3, 1344, 603288, 271310256] [4, 4, 2, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1734 : nodeE 9 [4, 1510, 616724, 271844872] [3, 1344, 603288, 271310256] [2, 3, 3, 2, 3, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1736 : nodeE 8 [5, 1782, 690708, 291968520] [3, 1344, 603288, 271310256] [4, 3, 2, 3, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1738 : nodeE 8 [4, 1544, 636376, 280373840] [3, 1344, 603288, 271310256] [2, 4, 2, 3, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1741 : nodeE 8 [4, 1546, 640052, 283193944] [4, 1650, 696924, 299962872] [3, 1, 3, 3, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1743 : nodeE 9 [3, 1274, 566068, 263070296] [3, 1344, 603288, 271310256] [2, 2, 2, 3, 3, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1747 : nodeE 7 [4, 1616, 683032, 303071984] [5, 1956, 790560, 328615488] [0, 4, 3, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1750 : nodeE 8 [5, 1924, 780776, 335245840] [5, 2028, 837216, 351313632] [2, 4, 0, 4, 1, 0, 2, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
