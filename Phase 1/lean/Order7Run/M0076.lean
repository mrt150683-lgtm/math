import Order7Split
import Order7Run.M0073

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1753 : nodeE 8 [4, 1584, 667488, 298064256] [4, 1686, 720252, 311311944] [3, 2, 1, 4, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1755 : nodeE 7 [4, 1618, 687140, 306593224] [4, 1686, 720252, 311311944] [3, 1, 4, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1757 : nodeE 7 [3, 1312, 593504, 277940608] [5, 1956, 790560, 328615488] [0, 2, 4, 1, 0, 2, 3] = true :=
  by decide +kernel

theorem t1761 : nodeE 8 [5, 1848, 725904, 305505216] [4, 1684, 715688, 306966256] [2, 4, 4, 0, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1765 : nodeE 8 [4, 1436, 565960, 245625488] [3, 1304, 571288, 252094256] [3, 4, 2, 1, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1768 : nodeE 8 [4, 1438, 569636, 248445592] [3, 1304, 571288, 252094256] [4, 2, 3, 1, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1770 : nodeE 9 [4, 1440, 572904, 250674912] [3, 1304, 571288, 252094256] [3, 2, 3, 3, 1, 2, 0, 2, 3] = true :=
  by decide +kernel

theorem t1772 : nodeE 8 [4, 1472, 589288, 256974560] [3, 1304, 571288, 252094256] [3, 3, 3, 1, 2, 0, 2, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
