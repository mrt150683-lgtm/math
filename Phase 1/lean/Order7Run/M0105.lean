import Order7Split
import Order7Run.M0024
import Order7Run.M0025
import Order7Run.M0102

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t575 : nodeE 8 [3, 998, 344020, 122864264] [2, 760, 288800, 109744000] [3, 3, 2, 0, 3, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 998, 344020, 122864264], [2, 760, 288800, 109744000], [2, 3, 3, 2, 0, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t574, trivial⟩

theorem t578 : nodeE 7 [3, 1032, 363672, 131393232] [2, 760, 288800, 109744000] [4, 2, 0, 3, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1032, 363672, 131393232], [3, 1032, 362784, 129867648], [1, 4, 2, 0, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t577, trivial⟩

theorem t581 : nodeE 7 [2, 762, 293364, 114089688] [3, 1066, 382436, 138396616] [1, 3, 0, 3, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1034, 367348, 134213336], [3, 1066, 382436, 138396616], [3, 1, 3, 0, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t580, trivial⟩

theorem t583 : nodeE 8 [2, 762, 293364, 114089688] [3, 1032, 362784, 129867648] [1, 2, 3, 0, 3, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 1002, 350964, 127913688], [3, 1032, 362784, 129867648], [3, 1, 2, 3, 0, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t582, trivial⟩

theorem t588 : nodeE 6 [3, 1104, 410328, 154091376] [2, 760, 288800, 109744000] [4, 0, 3, 2, 2, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1104, 410328, 154091376], [4, 1372, 476072, 167049232], [0, 4, 0, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t587, trivial⟩

theorem t591 : nodeE 8 [4, 1270, 418004, 142987912] [3, 1064, 378328, 134875376] [4, 3, 0, 1, 3, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([4, 1270, 418004, 142987912], [3, 1064, 378328, 134875376], [2, 4, 3, 0, 1, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t590, trivial⟩

theorem t594 : nodeE 7 [3, 1032, 363672, 131393232] [3, 1064, 378328, 134875376] [4, 0, 1, 3, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1032, 363672, 131393232], [3, 1064, 378328, 134875376], [2, 4, 0, 1, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t593, trivial⟩

theorem t597 : nodeE 10 [2, 660, 234000, 87912000] [2, 722, 261364, 94873688] [2, 3, 2, 2, 1, 1, 3, 2, 2, 2] = true :=
  nodeE_split 10 (by decide) [([4, 1024, 300248, 99969136], [2, 722, 261364, 94873688], [4, 2, 3, 2, 2, 1, 1, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t596, trivial⟩

theorem t601 : nodeE 8 [2, 692, 250384, 94211648] [2, 722, 261364, 94873688] [3, 2, 1, 1, 3, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 692, 250384, 94211648], [2, 722, 261364, 94873688], [2, 3, 2, 1, 1, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t600, trivial⟩

end SevenDeck.Order7.Run
