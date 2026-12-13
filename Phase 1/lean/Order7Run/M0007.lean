import Order7Split
import Order7Run.M0004

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t167 : nodeE 8 [4, 1574, 640228, 266910776] [4, 1572, 638472, 267950832] [3, 1, 2, 0, 4, 3, 1, 2] = true :=
  by decide +kernel

theorem t169 : nodeE 8 [3, 1302, 566244, 246787128] [4, 1538, 618820, 259421864] [1, 2, 2, 0, 4, 3, 1, 2] = true :=
  by decide +kernel

theorem t172 : nodeE 8 [4, 1644, 683208, 286788816] [5, 1878, 732108, 296603448] [2, 0, 3, 0, 4, 3, 1, 2] = true :=
  by decide +kernel

theorem t176 : nodeE 8 [4, 1574, 640228, 266910776] [4, 1570, 634364, 264429592] [3, 2, 0, 1, 4, 3, 1, 2] = true :=
  by decide +kernel

theorem t178 : nodeE 8 [4, 1608, 659880, 275439744] [5, 1842, 708348, 284553240] [1, 3, 0, 1, 4, 3, 1, 2] = true :=
  by decide +kernel

theorem t181 : nodeE 8 [4, 1574, 640228, 266910776] [5, 1840, 704672, 281733136] [3, 0, 1, 1, 4, 3, 1, 2] = true :=
  by decide +kernel

theorem t183 : nodeE 8 [3, 1302, 566244, 246787128] [5, 1806, 685020, 273204168] [1, 1, 1, 1, 4, 3, 1, 2] = true :=
  by decide +kernel

theorem t189 : nodeE 7 [5, 1952, 781888, 320748560] [3, 1346, 608836, 277730216] [3, 3, 3, 0, 4, 1, 2] = true :=
  by decide +kernel

theorem t191 : nodeE 8 [5, 1988, 805216, 332097632] [4, 1652, 702472, 306382832] [2, 1, 4, 3, 0, 4, 1, 2] = true :=
  by decide +kernel

theorem t193 : nodeE 7 [5, 1988, 805216, 332097632] [5, 1958, 796108, 335035448] [0, 4, 3, 0, 4, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
