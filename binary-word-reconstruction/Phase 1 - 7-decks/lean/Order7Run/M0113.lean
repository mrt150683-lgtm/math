import Order7Split
import Order7Run.M0035
import Order7Run.M0036
import Order7Run.M0110

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t824 : nodeE 7 [4, 1652, 702472, 306382832] [4, 1684, 715688, 306966256] [3, 2, 0, 4, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1652, 702472, 306382832], [5, 1956, 789672, 327089904], [1, 3, 2, 0, 4, 0, 3, 2])]
    (by decide +kernel) ⟨t823, trivial⟩

theorem t828 : nodeE 6 [4, 1688, 725800, 317731904] [4, 1684, 715688, 306966256] [3, 0, 4, 0, 3, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1688, 725800, 317731904], [5, 1990, 809324, 335618872], [1, 3, 0, 4, 0, 3, 2]), ([4, 1688, 725800, 317731904], [6, 2296, 902960, 364271488], [0, 3, 0, 4, 0, 3, 2])]
    (by decide +kernel) ⟨t826, t827, trivial⟩

theorem t831 : nodeE 7 [4, 1652, 702472, 306382832] [5, 1988, 805216, 332097632] [3, 0, 1, 4, 0, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1652, 702472, 306382832], [5, 1988, 805216, 332097632], [2, 3, 0, 1, 4, 0, 3, 2])]
    (by decide +kernel) ⟨t830, trivial⟩

theorem t835 : nodeE 6 [3, 1346, 608836, 277730216] [4, 1646, 688252, 292095944] [1, 1, 4, 0, 3, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1346, 608836, 277730216], [5, 1952, 781888, 320748560], [1, 1, 1, 4, 0, 3, 2])]
    (by decide +kernel) ⟨t834, trivial⟩

theorem t840 : nodeE 7 [4, 1534, 611036, 253080520] [3, 1302, 566244, 246787128] [3, 3, 3, 0, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1806, 685020, 273204168], [3, 1302, 566244, 246787128], [3, 3, 3, 3, 0, 1, 3, 2])]
    (by decide +kernel) ⟨t839, trivial⟩

theorem t842 : nodeE 7 [5, 1840, 704672, 281733136] [3, 1302, 566244, 246787128] [4, 3, 3, 0, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1840, 704672, 281733136], [4, 1574, 640228, 266910776], [1, 4, 3, 3, 0, 1, 3, 2])]
    (by decide +kernel) ⟨t841, trivial⟩

theorem t845 : nodeE 7 [4, 1570, 634364, 264429592] [4, 1608, 659880, 275439744] [1, 4, 3, 0, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1842, 708348, 284553240], [4, 1608, 659880, 275439744], [3, 1, 4, 3, 0, 1, 3, 2])]
    (by decide +kernel) ⟨t844, trivial⟩

theorem t847 : nodeE 7 [4, 1570, 634364, 264429592] [3, 1302, 566244, 246787128] [2, 4, 3, 0, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1570, 634364, 264429592], [4, 1574, 640228, 266910776], [1, 2, 4, 3, 0, 1, 3, 2])]
    (by decide +kernel) ⟨t846, trivial⟩

theorem t851 : nodeE 7 [5, 1878, 732108, 296603448] [4, 1644, 683208, 286788816] [4, 1, 4, 0, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1878, 732108, 296603448], [4, 1644, 683208, 286788816], [2, 4, 1, 4, 0, 1, 3, 2])]
    (by decide +kernel) ⟨t850, trivial⟩

end SevenDeck.Order7.Run
