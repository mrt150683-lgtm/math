import Order7Split
import Order7Run.M0081

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1940 : nodeE 8 [6, 2512, 1108808, 514791520] [6, 2586, 1152300, 526019208] [1, 3, 3, 4, 0, 1, 0, 4] = true :=
  by decide +kernel

theorem t1943 : nodeE 8 [7, 2820, 1206120, 546264240] [7, 2926, 1265588, 563200792] [3, 0, 4, 4, 0, 1, 0, 4] = true :=
  by decide +kernel

theorem t1945 : nodeE 7 [6, 2548, 1132136, 526140592] [6, 2620, 1171952, 534548176] [1, 4, 4, 0, 1, 0, 4] = true :=
  by decide +kernel

theorem t1949 : nodeE 8 [6, 2296, 967976, 445294816] [4, 1894, 901916, 431807560] [4, 3, 3, 2, 1, 1, 0, 4] = true :=
  by decide +kernel

theorem t1951 : nodeE 8 [5, 2058, 913644, 433700136] [5, 2166, 975900, 451931208] [1, 4, 3, 2, 1, 1, 0, 4] = true :=
  by decide +kernel

theorem t1954 : nodeE 8 [5, 2060, 917320, 436520240] [4, 1894, 901916, 431807560] [3, 2, 4, 2, 1, 1, 0, 4] = true :=
  by decide +kernel

theorem t1956 : nodeE 7 [4, 1788, 843336, 416396592] [5, 2200, 995552, 460460176] [1, 4, 2, 1, 1, 0, 4] = true :=
  by decide +kernel

theorem t1959 : nodeE 8 [6, 2368, 1015064, 468694096] [5, 2236, 1018880, 471809248] [3, 4, 1, 3, 1, 1, 0, 4] = true :=
  by decide +kernel

theorem t1962 : nodeE 8 [4, 1756, 827792, 411388864] [4, 1894, 901916, 431807560] [3, 2, 2, 3, 1, 1, 0, 4] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
