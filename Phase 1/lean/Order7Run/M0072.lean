import Order7Split
import Order7Run.M0069

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1664 : nodeE 8 [4, 1510, 616724, 271844872] [4, 1610, 666364, 283645592] [3, 3, 0, 3, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1666 : nodeE 7 [4, 1544, 636376, 280373840] [4, 1610, 666364, 283645592] [4, 0, 3, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1668 : nodeE 7 [2, 932, 449104, 223068608] [4, 1574, 643036, 272296520] [1, 1, 3, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1671 : nodeE 5 [1, 552, 304704, 168196608] [4, 1686, 721236, 313386216] [0, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1673 : nodeE 9 [5, 1642, 603908, 250920520] [3, 1266, 544836, 239298216] [3, 4, 3, 2, 0, 2, 2, 1, 3] = true :=
  by decide +kernel

theorem t1676 : nodeE 8 [3, 1164, 491976, 225501840] [3, 1266, 544836, 239298216] [2, 4, 2, 0, 2, 2, 1, 3] = true :=
  by decide +kernel

theorem t1679 : nodeE 8 [2, 894, 421668, 208198296] [3, 1266, 544836, 239298216] [2, 2, 3, 0, 2, 2, 1, 3] = true :=
  by decide +kernel

theorem t1683 : nodeE 8 [4, 1436, 565960, 245625488] [4, 1570, 634364, 264429592] [3, 4, 0, 1, 2, 2, 1, 3] = true :=
  by decide +kernel

theorem t1686 : nodeE 8 [3, 1096, 452672, 208443904] [3, 1228, 517400, 224427904] [4, 2, 1, 1, 2, 2, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
