import Order7Split
import Order7Run.M0030

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t762 : nodeE 8 [5, 1844, 712456, 288074480] [4, 1608, 660816, 277225632] [3, 3, 0, 4, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t764 : nodeE 8 [5, 1878, 732108, 296603448] [5, 1880, 734800, 297349280] [1, 4, 0, 4, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t767 : nodeE 8 [4, 1538, 618820, 259421864] [4, 1572, 637488, 265876560] [3, 1, 1, 4, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t769 : nodeE 8 [3, 1266, 544836, 239298216] [3, 1266, 543852, 237223944] [2, 2, 1, 4, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t772 : nodeE 8 [3, 1266, 544836, 239298216] [4, 1536, 614160, 254527488] [2, 0, 2, 4, 2, 0, 3, 2] = true :=
  by decide +kernel

theorem t777 : nodeE 8 [6, 2222, 853636, 340950824] [5, 1956, 789672, 327089904] [1, 4, 4, 0, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t781 : nodeE 8 [4, 1538, 619708, 260947448] [3, 1304, 571288, 252094256] [2, 4, 2, 1, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t784 : nodeE 8 [4, 1540, 623384, 263767552] [3, 1304, 571288, 252094256] [3, 2, 3, 1, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t786 : nodeE 8 [4, 1574, 643036, 272296520] [4, 1576, 645272, 272217904] [1, 3, 3, 1, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t789 : nodeE 8 [5, 1882, 740348, 303769240] [5, 1916, 758560, 309399488] [3, 0, 4, 1, 3, 0, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
