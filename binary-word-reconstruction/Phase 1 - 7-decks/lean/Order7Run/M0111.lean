import Order7Split
import Order7Run.M0033
import Order7Run.M0034
import Order7Run.M0108

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t770 : nodeE 7 [3, 1266, 544836, 239298216] [3, 1266, 543852, 237223944] [2, 1, 4, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1266, 544836, 239298216], [3, 1266, 543852, 237223944], [2, 2, 1, 4, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t769, trivial⟩

theorem t773 : nodeE 7 [3, 1266, 544836, 239298216] [4, 1536, 614160, 254527488] [0, 2, 4, 2, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1266, 544836, 239298216], [4, 1536, 614160, 254527488], [2, 0, 2, 4, 2, 0, 3, 2])]
    (by decide +kernel) ⟨t772, trivial⟩

theorem t778 : nodeE 7 [6, 2222, 853636, 340950824] [4, 1684, 715688, 306966256] [4, 4, 0, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([6, 2222, 853636, 340950824], [5, 1956, 789672, 327089904], [1, 4, 4, 0, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t777, trivial⟩

theorem t782 : nodeE 7 [4, 1538, 619708, 260947448] [3, 1304, 571288, 252094256] [4, 2, 1, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1538, 619708, 260947448], [3, 1304, 571288, 252094256], [2, 4, 2, 1, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t781, trivial⟩

theorem t785 : nodeE 7 [3, 1268, 549400, 243643904] [3, 1304, 571288, 252094256] [2, 3, 1, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1540, 623384, 263767552], [3, 1304, 571288, 252094256], [3, 2, 3, 1, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t784, trivial⟩

theorem t787 : nodeE 7 [4, 1574, 643036, 272296520] [3, 1304, 571288, 252094256] [3, 3, 1, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1574, 643036, 272296520], [4, 1576, 645272, 272217904], [1, 3, 3, 1, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t786, trivial⟩

theorem t790 : nodeE 7 [4, 1610, 666364, 283645592] [5, 1916, 758560, 309399488] [0, 4, 1, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1882, 740348, 303769240], [5, 1916, 758560, 309399488], [3, 0, 4, 1, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t789, trivial⟩

theorem t792 : nodeE 7 [4, 1610, 666364, 283645592] [4, 1610, 664924, 280746872] [1, 4, 1, 3, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1610, 666364, 283645592], [5, 1882, 738908, 300870520], [1, 1, 4, 1, 3, 0, 3, 2])]
    (by decide +kernel) ⟨t791, trivial⟩

end SevenDeck.Order7.Run
