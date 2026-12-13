import Order7Split
import Order7Run.M0017
import Order7Run.M0018
import Order7Run.M0019
import Order7Run.M0098

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t419 : nodeE 7 [2, 722, 261364, 94873688] [2, 726, 270036, 102740616] [1, 3, 3, 1, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 994, 335348, 114997336], [2, 726, 270036, 102740616], [3, 1, 3, 3, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t418, trivial⟩

theorem t421 : nodeE 8 [2, 722, 261364, 94873688] [2, 692, 250384, 94211648] [1, 2, 3, 3, 1, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 722, 261364, 94873688], [2, 692, 250384, 94211648], [2, 1, 2, 3, 3, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t420, trivial⟩

theorem t423 : nodeE 10 [2, 722, 261364, 94873688] [2, 660, 234000, 87912000] [2, 1, 2, 2, 3, 3, 1, 2, 2, 2] = true :=
  nodeE_split 10 (by decide) [([2, 722, 261364, 94873688], [4, 1024, 300248, 99969136], [0, 2, 1, 2, 2, 3, 3, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t422, trivial⟩

theorem t430 : nodeE 7 [3, 1064, 378328, 134875376] [3, 1032, 363672, 131393232] [0, 4, 3, 1, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1064, 378328, 134875376], [3, 1032, 363672, 131393232], [2, 0, 4, 3, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t429, trivial⟩

theorem t432 : nodeE 8 [3, 1064, 378328, 134875376] [4, 1270, 418004, 142987912] [0, 1, 4, 3, 1, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 1064, 378328, 134875376], [4, 1270, 418004, 142987912], [2, 0, 1, 4, 3, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t431, trivial⟩

theorem t437 : nodeE 6 [2, 760, 288800, 109744000] [3, 1104, 410328, 154091376] [0, 4, 1, 2, 2, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1372, 476072, 167049232], [3, 1104, 410328, 154091376], [4, 0, 4, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t436, trivial⟩

theorem t439 : nodeE 8 [3, 1032, 362784, 129867648] [2, 762, 293364, 114089688] [3, 2, 1, 4, 1, 2, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 1032, 362784, 129867648], [3, 1002, 350964, 127913688], [1, 3, 2, 1, 4, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t438, trivial⟩

theorem t443 : nodeE 7 [3, 1066, 382436, 138396616] [2, 762, 293364, 114089688] [3, 1, 4, 1, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1066, 382436, 138396616], [3, 1034, 367348, 134213336], [1, 3, 1, 4, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t442, trivial⟩

theorem t446 : nodeE 7 [2, 760, 288800, 109744000] [3, 1032, 363672, 131393232] [0, 2, 4, 1, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1032, 362784, 129867648], [3, 1032, 363672, 131393232], [3, 0, 2, 4, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t445, trivial⟩

end SevenDeck.Order7.Run
