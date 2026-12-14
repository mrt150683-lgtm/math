import Order7Split
import Order7Run.M0075

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1798 : nodeE 6 [2, 972, 481104, 242284608] [5, 2026, 832652, 346967944] [1, 0, 3, 0, 2, 3] = true :=
  by decide +kernel

theorem t1800 : nodeE 6 [2, 972, 481104, 242284608] [5, 1988, 805216, 332097632] [0, 1, 3, 0, 2, 3] = true :=
  by decide +kernel

theorem t1804 : nodeE 8 [5, 1814, 706252, 296976248] [4, 1682, 710644, 301659128] [3, 3, 4, 1, 0, 1, 2, 3] = true :=
  by decide +kernel

theorem t1806 : nodeE 8 [5, 1848, 725904, 305505216] [5, 1954, 784628, 321782776] [1, 4, 4, 1, 0, 1, 2, 3] = true :=
  by decide +kernel

theorem t1810 : nodeE 9 [5, 1642, 603908, 250920520] [3, 1302, 566244, 246787128] [3, 4, 3, 2, 2, 0, 1, 2, 3] = true :=
  by decide +kernel

theorem t1813 : nodeE 8 [4, 1436, 565960, 245625488] [3, 1302, 566244, 246787128] [3, 4, 2, 2, 0, 1, 2, 3] = true :=
  by decide +kernel

theorem t1816 : nodeE 8 [3, 1166, 495652, 228321944] [3, 1302, 566244, 246787128] [3, 2, 3, 2, 0, 1, 2, 3] = true :=
  by decide +kernel

theorem t1820 : nodeE 7 [2, 932, 449104, 223068608] [4, 1644, 683208, 286788816] [2, 1, 3, 0, 1, 2, 3] = true :=
  by decide +kernel

theorem t1822 : nodeE 6 [2, 932, 449104, 223068608] [5, 1986, 800172, 326790504] [0, 3, 0, 1, 2, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
