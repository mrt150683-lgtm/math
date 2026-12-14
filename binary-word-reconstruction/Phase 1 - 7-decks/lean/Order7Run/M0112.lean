import Order7Split
import Order7Run.M0034
import Order7Run.M0035
import Order7Run.M0109

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t796 : nodeE 7 [4, 1538, 619708, 260947448] [4, 1608, 660816, 277225632] [4, 0, 2, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([6, 2082, 767676, 301194744], [4, 1608, 660816, 277225632], [4, 4, 0, 2, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t795, trivial⟩

theorem t799 : nodeE 7 [2, 926, 432436, 203642216] [3, 1266, 543852, 237223944] [2, 1, 2, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1470, 580404, 243889512], [3, 1266, 543852, 237223944], [4, 2, 1, 2, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t798, trivial⟩

theorem t801 : nodeE 7 [3, 1232, 526072, 232294832] [3, 1266, 543852, 237223944] [3, 1, 2, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1232, 526072, 232294832], [3, 1266, 543852, 237223944], [2, 3, 1, 2, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t800, trivial⟩

theorem t803 : nodeE 7 [4, 1538, 619708, 260947448] [3, 1266, 543852, 237223944] [4, 1, 2, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1538, 619708, 260947448], [5, 1810, 691820, 277471240], [0, 4, 1, 2, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t802, trivial⟩

theorem t806 : nodeE 7 [2, 926, 432436, 203642216] [3, 1230, 520524, 225874872] [1, 2, 2, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([2, 926, 432436, 203642216], [3, 1230, 520524, 225874872], [2, 1, 2, 2, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t805, trivial⟩

theorem t808 : nodeE 7 [2, 926, 432436, 203642216] [2, 924, 426888, 197222256] [2, 2, 2, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([2, 926, 432436, 203642216], [3, 1196, 500872, 217345904], [1, 2, 2, 2, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t807, trivial⟩

theorem t812 : nodeE 7 [3, 1306, 576836, 258514216] [4, 1608, 660816, 277225632] [2, 0, 3, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1306, 576836, 258514216], [4, 1608, 660816, 277225632], [2, 2, 0, 3, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t811, trivial⟩

theorem t819 : nodeE 7 [5, 1958, 796108, 335035448] [5, 2026, 832652, 346967944] [4, 1, 0, 4, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([6, 2230, 870092, 355159096], [5, 2026, 832652, 346967944], [3, 4, 1, 0, 4, 0, 3, 2])]
    (by decide +kernel) ⟨t818, trivial⟩

theorem t822 : nodeE 7 [3, 1346, 608836, 277730216] [4, 1684, 715688, 306966256] [2, 2, 0, 4, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1618, 682820, 297853864], [4, 1684, 715688, 306966256], [3, 2, 2, 0, 4, 0, 3, 2])]
    (by decide +kernel) ⟨t821, trivial⟩

end SevenDeck.Order7.Run
