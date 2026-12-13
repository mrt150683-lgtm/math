import Order7Split
import Order7Run.M0007
import Order7Run.M0008
import Order7Run.M0090

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t170 : nodeE 7 [3, 1302, 566244, 246787128] [3, 1266, 544836, 239298216] [2, 2, 0, 4, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1302, 566244, 246787128], [4, 1538, 618820, 259421864], [1, 2, 2, 0, 4, 3, 1, 2])]
    (by decide +kernel) ⟨t169, trivial⟩

theorem t173 : nodeE 7 [4, 1644, 683208, 286788816] [5, 1878, 732108, 296603448] [0, 3, 0, 4, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1644, 683208, 286788816], [5, 1878, 732108, 296603448], [2, 0, 3, 0, 4, 3, 1, 2])]
    (by decide +kernel) ⟨t172, trivial⟩

theorem t177 : nodeE 7 [3, 1302, 566244, 246787128] [4, 1570, 634364, 264429592] [2, 0, 1, 4, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1574, 640228, 266910776], [4, 1570, 634364, 264429592], [3, 2, 0, 1, 4, 3, 1, 2])]
    (by decide +kernel) ⟨t176, trivial⟩

theorem t179 : nodeE 7 [4, 1608, 659880, 275439744] [4, 1570, 634364, 264429592] [3, 0, 1, 4, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1608, 659880, 275439744], [5, 1842, 708348, 284553240], [1, 3, 0, 1, 4, 3, 1, 2])]
    (by decide +kernel) ⟨t178, trivial⟩

theorem t182 : nodeE 7 [3, 1302, 566244, 246787128] [5, 1840, 704672, 281733136] [0, 1, 1, 4, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1574, 640228, 266910776], [5, 1840, 704672, 281733136], [3, 0, 1, 1, 4, 3, 1, 2])]
    (by decide +kernel) ⟨t181, trivial⟩

theorem t184 : nodeE 7 [3, 1302, 566244, 246787128] [4, 1534, 611036, 253080520] [1, 1, 1, 4, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1302, 566244, 246787128], [5, 1806, 685020, 273204168], [1, 1, 1, 1, 4, 3, 1, 2])]
    (by decide +kernel) ⟨t183, trivial⟩

theorem t190 : nodeE 6 [4, 1646, 688252, 292095944] [3, 1346, 608836, 277730216] [3, 3, 0, 4, 1, 2] = true :=
  nodeE_split 6 (by decide) [([5, 1952, 781888, 320748560], [3, 1346, 608836, 277730216], [3, 3, 3, 0, 4, 1, 2])]
    (by decide +kernel) ⟨t189, trivial⟩

theorem t192 : nodeE 7 [5, 1988, 805216, 332097632] [4, 1652, 702472, 306382832] [1, 4, 3, 0, 4, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1988, 805216, 332097632], [4, 1652, 702472, 306382832], [2, 1, 4, 3, 0, 4, 1, 2])]
    (by decide +kernel) ⟨t191, trivial⟩

theorem t198 : nodeE 6 [4, 1684, 715688, 306966256] [4, 1688, 725800, 317731904] [1, 4, 0, 4, 1, 2] = true :=
  nodeE_split 6 (by decide) [([5, 1990, 809324, 335618872], [4, 1688, 725800, 317731904], [3, 1, 4, 0, 4, 1, 2]), ([6, 2296, 902960, 364271488], [4, 1688, 725800, 317731904], [4, 1, 4, 0, 4, 1, 2])]
    (by decide +kernel) ⟨t196, t197, trivial⟩

end SevenDeck.Order7.Run
