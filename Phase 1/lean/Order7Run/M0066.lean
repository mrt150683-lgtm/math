import Order7Split
import Order7Run.M0063

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1522 : nodeE 7 [3, 1312, 593504, 277940608] [5, 1922, 773716, 325472264] [0, 1, 4, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1526 : nodeE 8 [6, 2198, 859324, 359715176] [4, 1728, 758280, 337909344] [3, 4, 3, 0, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1529 : nodeE 8 [5, 1928, 789016, 342411632] [4, 1728, 758280, 337909344] [3, 2, 4, 0, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1531 : nodeE 8 [5, 1962, 808668, 350940600] [5, 2000, 832264, 358032992] [1, 3, 4, 0, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1535 : nodeE 8 [6, 2128, 816344, 339837136] [4, 1690, 730844, 323039032] [4, 4, 1, 1, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1538 : nodeE 9 [4, 1516, 629072, 282531904] [3, 1348, 613880, 283037344] [2, 4, 2, 2, 1, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1541 : nodeE 10 [4, 1518, 632340, 284761224] [3, 1348, 613880, 283037344] [2, 3, 2, 3, 2, 1, 3, 1, 1, 3] = true :=
  by decide +kernel

theorem t1544 : nodeE 10 [4, 1550, 648724, 291060872] [4, 1558, 657980, 292298344] [1, 2, 3, 3, 2, 1, 3, 1, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
