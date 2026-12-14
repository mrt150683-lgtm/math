import Order7Split
import Order7Run.M0067

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1618 : nodeE 8 [4, 1584, 667488, 298064256] [4, 1652, 702472, 306382832] [3, 1, 2, 4, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1620 : nodeE 7 [3, 1312, 593504, 277940608] [3, 1346, 608836, 277730216] [2, 2, 4, 0, 2, 1, 3] = true :=
  by decide +kernel

theorem t1624 : nodeE 9 [5, 1712, 646888, 270798560] [3, 1306, 576836, 258514216] [3, 3, 3, 3, 1, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1626 : nodeE 9 [5, 1744, 663272, 277098208] [4, 1546, 634436, 272338216] [1, 4, 3, 3, 1, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1629 : nodeE 8 [4, 1506, 608940, 265503528] [3, 1306, 576836, 258514216] [2, 4, 3, 1, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1632 : nodeE 8 [5, 1780, 686600, 288447280] [4, 1612, 670472, 287166832] [4, 1, 4, 1, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1634 : nodeE 9 [4, 1476, 596232, 262023984] [3, 1306, 576836, 258514216] [3, 2, 2, 4, 1, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1639 : nodeE 8 [3, 1164, 491976, 225501840] [3, 1268, 549400, 243643904] [2, 4, 1, 2, 1, 2, 1, 3] = true :=
  by decide +kernel

theorem t1640 : nodeE 8 [4, 1436, 565960, 245625488] [3, 1268, 549400, 243643904] [3, 4, 1, 2, 1, 2, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
