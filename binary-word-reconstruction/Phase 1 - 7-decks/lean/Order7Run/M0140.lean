import Order7Split
import Order7Run.M0072
import Order7Run.M0073
import Order7Run.M0074
import Order7Run.M0137

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1677 : nodeE 7 [3, 1164, 491976, 225501840] [3, 1266, 544836, 239298216] [4, 2, 0, 2, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1164, 491976, 225501840], [3, 1266, 544836, 239298216], [2, 4, 2, 0, 2, 2, 1, 3])]
    (by decide +kernel) ⟨t1676, trivial⟩

theorem t1680 : nodeE 7 [2, 894, 421668, 208198296] [3, 1266, 544836, 239298216] [2, 3, 0, 2, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([2, 894, 421668, 208198296], [3, 1266, 544836, 239298216], [2, 2, 3, 0, 2, 2, 1, 3])]
    (by decide +kernel) ⟨t1679, trivial⟩

theorem t1684 : nodeE 7 [3, 1164, 491976, 225501840] [4, 1570, 634364, 264429592] [4, 0, 1, 2, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1436, 565960, 245625488], [4, 1570, 634364, 264429592], [3, 4, 0, 1, 2, 2, 1, 3])]
    (by decide +kernel) ⟨t1683, trivial⟩

theorem t1687 : nodeE 7 [1, 552, 304704, 168196608] [3, 1228, 517400, 224427904] [2, 1, 1, 2, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1096, 452672, 208443904], [3, 1228, 517400, 224427904], [4, 2, 1, 1, 2, 2, 1, 3])]
    (by decide +kernel) ⟨t1686, trivial⟩

theorem t1693 : nodeE 7 [5, 1968, 822384, 364114656] [5, 2106, 897636, 387474216] [4, 3, 0, 0, 3, 1, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2240, 896368, 384238304], [5, 2106, 897636, 387474216], [3, 4, 3, 0, 0, 3, 1, 3])]
    (by decide +kernel) ⟨t1692, trivial⟩

theorem t1697 : nodeE 6 [4, 1698, 752076, 346811112] [5, 2106, 897636, 387474216] [4, 0, 0, 3, 1, 3] = true :=
  nodeE_split 6 (by decide) [([5, 2004, 845712, 375463728], [5, 2106, 897636, 387474216], [3, 4, 0, 0, 3, 1, 3]), ([4, 1698, 752076, 346811112], [5, 2106, 897636, 387474216], [2, 4, 0, 0, 3, 1, 3])]
    (by decide +kernel) ⟨t1695, t1696, trivial⟩

theorem t1700 : nodeE 6 [2, 1014, 518148, 266807736] [4, 1726, 753236, 332602216] [2, 1, 0, 3, 1, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1320, 611784, 295460352], [4, 1726, 753236, 332602216], [3, 2, 1, 0, 3, 1, 3])]
    (by decide +kernel) ⟨t1699, trivial⟩

theorem t1704 : nodeE 5 [2, 1014, 518148, 266807736] [3, 1346, 608836, 277730216] [2, 0, 3, 1, 3] = true :=
  nodeE_split 5 (by decide) [([2, 1014, 518148, 266807736], [5, 2030, 842764, 357733592], [0, 2, 0, 3, 1, 3])]
    (by decide +kernel) ⟨t1703, trivial⟩

theorem t1707 : nodeE 4 [2, 1014, 518148, 266807736] [2, 926, 432436, 203642216] [1, 3, 1, 3] = true :=
  nodeE_split 4 (by decide) [([2, 1014, 518148, 266807736], [4, 1686, 721236, 313386216], [0, 1, 3, 1, 3])]
    (by decide +kernel) ⟨t1706, trivial⟩

theorem t1711 : nodeE 7 [5, 1960, 804104, 346594912] [4, 1764, 779688, 345398256] [3, 3, 4, 0, 0, 2, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2232, 878088, 366718560], [4, 1764, 779688, 345398256], [3, 3, 3, 4, 0, 0, 2, 3])]
    (by decide +kernel) ⟨t1710, trivial⟩

end SevenDeck.Order7.Run
