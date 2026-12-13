import Order7Split
import Order7Run.M0009
import Order7Run.M0010
import Order7Run.M0092

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t228 : nodeE 7 [4, 1608, 660816, 277225632] [4, 1538, 619708, 260947448] [0, 4, 2, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1608, 660816, 277225632], [6, 2082, 767676, 301194744], [0, 0, 4, 2, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t227, trivial⟩

theorem t232 : nodeE 7 [4, 1610, 664924, 280746872] [4, 1610, 666364, 283645592] [3, 0, 3, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1882, 738908, 300870520], [4, 1610, 666364, 283645592], [3, 3, 0, 3, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t231, trivial⟩

theorem t234 : nodeE 7 [5, 1916, 758560, 309399488] [4, 1610, 666364, 283645592] [4, 0, 3, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1916, 758560, 309399488], [5, 1882, 740348, 303769240], [1, 4, 0, 3, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t233, trivial⟩

theorem t237 : nodeE 7 [3, 1304, 571288, 252094256] [4, 1574, 643036, 272296520] [1, 1, 3, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1576, 645272, 272217904], [4, 1574, 643036, 272296520], [3, 1, 1, 3, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t236, trivial⟩

theorem t239 : nodeE 7 [3, 1304, 571288, 252094256] [3, 1268, 549400, 243643904] [2, 1, 3, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1304, 571288, 252094256], [4, 1540, 623384, 263767552], [1, 2, 1, 3, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t238, trivial⟩

theorem t242 : nodeE 7 [3, 1304, 571288, 252094256] [4, 1538, 619708, 260947448] [0, 2, 3, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1304, 571288, 252094256], [4, 1538, 619708, 260947448], [2, 0, 2, 3, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t241, trivial⟩

theorem t246 : nodeE 7 [4, 1684, 715688, 306966256] [6, 2222, 853636, 340950824] [0, 0, 4, 1, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1956, 789672, 327089904], [6, 2222, 853636, 340950824], [3, 0, 0, 4, 1, 4, 1, 2])]
    (by decide +kernel) ⟨t245, trivial⟩

theorem t251 : nodeE 7 [4, 1536, 614160, 254527488] [3, 1266, 544836, 239298216] [4, 2, 0, 2, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1536, 614160, 254527488], [3, 1266, 544836, 239298216], [2, 4, 2, 0, 2, 4, 1, 2])]
    (by decide +kernel) ⟨t250, trivial⟩

end SevenDeck.Order7.Run
