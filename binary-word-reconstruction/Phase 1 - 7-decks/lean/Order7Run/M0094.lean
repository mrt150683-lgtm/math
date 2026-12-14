import Order7Split
import Order7Run.M0008
import Order7Run.M0009
import Order7Run.M0091

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t200 : nodeE 7 [4, 1684, 715688, 306966256] [4, 1652, 702472, 306382832] [1, 2, 4, 0, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1956, 789672, 327089904], [4, 1652, 702472, 306382832], [3, 1, 2, 4, 0, 4, 1, 2])]
    (by decide +kernel) ⟨t199, trivial⟩

theorem t202 : nodeE 7 [4, 1684, 715688, 306966256] [3, 1346, 608836, 277730216] [2, 2, 4, 0, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1684, 715688, 306966256], [4, 1618, 682820, 297853864], [1, 2, 2, 4, 0, 4, 1, 2])]
    (by decide +kernel) ⟨t201, trivial⟩

theorem t205 : nodeE 7 [5, 2026, 832652, 346967944] [5, 1958, 796108, 335035448] [0, 3, 4, 0, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 2026, 832652, 346967944], [6, 2230, 870092, 355159096], [1, 0, 3, 4, 0, 4, 1, 2])]
    (by decide +kernel) ⟨t204, trivial⟩

theorem t210 : nodeE 7 [4, 1608, 660816, 277225632] [3, 1306, 576836, 258514216] [2, 4, 1, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1608, 660816, 277225632], [3, 1306, 576836, 258514216], [2, 2, 4, 1, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t209, trivial⟩

theorem t216 : nodeE 7 [2, 924, 426888, 197222256] [2, 926, 432436, 203642216] [2, 2, 2, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1196, 500872, 217345904], [2, 926, 432436, 203642216], [3, 2, 2, 2, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t215, trivial⟩

theorem t218 : nodeE 7 [3, 1230, 520524, 225874872] [2, 926, 432436, 203642216] [3, 2, 2, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1230, 520524, 225874872], [2, 926, 432436, 203642216], [2, 3, 2, 2, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t217, trivial⟩

theorem t221 : nodeE 7 [3, 1266, 543852, 237223944] [4, 1538, 619708, 260947448] [0, 3, 2, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1810, 691820, 277471240], [4, 1538, 619708, 260947448], [4, 0, 3, 2, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t220, trivial⟩

theorem t223 : nodeE 7 [3, 1266, 543852, 237223944] [3, 1232, 526072, 232294832] [1, 3, 2, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1266, 543852, 237223944], [3, 1232, 526072, 232294832], [2, 1, 3, 2, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t222, trivial⟩

theorem t225 : nodeE 7 [3, 1266, 543852, 237223944] [2, 926, 432436, 203642216] [2, 3, 2, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1266, 543852, 237223944], [4, 1470, 580404, 243889512], [0, 2, 3, 2, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t224, trivial⟩

end SevenDeck.Order7.Run
