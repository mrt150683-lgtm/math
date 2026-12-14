import Order7Split
import Order7Run.M0033

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t834 : nodeE 7 [3, 1346, 608836, 277730216] [5, 1952, 781888, 320748560] [1, 1, 1, 4, 0, 3, 2] = true :=
  by decide +kernel

theorem t839 : nodeE 8 [5, 1806, 685020, 273204168] [3, 1302, 566244, 246787128] [3, 3, 3, 3, 0, 1, 3, 2] = true :=
  by decide +kernel

theorem t841 : nodeE 8 [5, 1840, 704672, 281733136] [4, 1574, 640228, 266910776] [1, 4, 3, 3, 0, 1, 3, 2] = true :=
  by decide +kernel

theorem t844 : nodeE 8 [5, 1842, 708348, 284553240] [4, 1608, 659880, 275439744] [3, 1, 4, 3, 0, 1, 3, 2] = true :=
  by decide +kernel

theorem t846 : nodeE 8 [4, 1570, 634364, 264429592] [4, 1574, 640228, 266910776] [1, 2, 4, 3, 0, 1, 3, 2] = true :=
  by decide +kernel

theorem t850 : nodeE 8 [5, 1878, 732108, 296603448] [4, 1644, 683208, 286788816] [2, 4, 1, 4, 0, 1, 3, 2] = true :=
  by decide +kernel

theorem t853 : nodeE 8 [4, 1538, 618820, 259421864] [3, 1302, 566244, 246787128] [3, 2, 2, 4, 0, 1, 3, 2] = true :=
  by decide +kernel

theorem t855 : nodeE 8 [4, 1572, 638472, 267950832] [4, 1574, 640228, 266910776] [1, 3, 2, 4, 0, 1, 3, 2] = true :=
  by decide +kernel

theorem t858 : nodeE 8 [5, 1880, 735784, 299423552] [5, 1914, 753516, 304092360] [3, 0, 3, 4, 0, 1, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
