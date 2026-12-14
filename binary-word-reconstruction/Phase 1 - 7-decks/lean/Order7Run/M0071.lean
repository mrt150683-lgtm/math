import Order7Split
import Order7Run.M0068

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1643 : nodeE 11 [3, 1064, 436288, 202144256] [2, 926, 432436, 203642216] [2, 2, 3, 3, 2, 2, 2, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1646 : nodeE 9 [2, 824, 378688, 188320256] [2, 926, 432436, 203642216] [2, 3, 2, 2, 2, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1648 : nodeE 11 [4, 1306, 496772, 217704904] [3, 1166, 490036, 217466216] [2, 3, 1, 4, 2, 2, 2, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1653 : nodeE 9 [2, 858, 398340, 196849224] [3, 1166, 490036, 217466216] [1, 2, 3, 2, 2, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1655 : nodeE 8 [2, 858, 398340, 196849224] [3, 1198, 506420, 223765864] [1, 3, 2, 2, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1658 : nodeE 9 [3, 1134, 479268, 222022296] [3, 1232, 526072, 232294832] [3, 2, 1, 3, 2, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1661 : nodeE 7 [2, 894, 421668, 208198296] [4, 1538, 619708, 260947448] [0, 3, 2, 1, 2, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
