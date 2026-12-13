import Order7Split
import Order7Run.M0007

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t241 : nodeE 8 [3, 1304, 571288, 252094256] [4, 1538, 619708, 260947448] [2, 0, 2, 3, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t245 : nodeE 8 [5, 1956, 789672, 327089904] [6, 2222, 853636, 340950824] [3, 0, 0, 4, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t250 : nodeE 8 [4, 1536, 614160, 254527488] [3, 1266, 544836, 239298216] [2, 4, 2, 0, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t253 : nodeE 8 [3, 1266, 543852, 237223944] [3, 1266, 544836, 239298216] [2, 2, 3, 0, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t255 : nodeE 8 [4, 1572, 637488, 265876560] [4, 1538, 618820, 259421864] [1, 3, 3, 0, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t258 : nodeE 8 [5, 1880, 734800, 297349280] [5, 1878, 732108, 296603448] [3, 0, 4, 0, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t260 : nodeE 8 [4, 1608, 660816, 277225632] [5, 1844, 712456, 288074480] [1, 1, 4, 0, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t264 : nodeE 8 [5, 1808, 688144, 274651136] [4, 1570, 634364, 264429592] [3, 4, 0, 1, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t267 : nodeE 8 [4, 1468, 574856, 237469552] [3, 1228, 517400, 224427904] [4, 2, 1, 1, 2, 4, 1, 2] = true :=
  by decide +kernel

theorem t269 : nodeE 8 [3, 1230, 520524, 225874872] [3, 1228, 517400, 224427904] [2, 3, 1, 1, 2, 4, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
