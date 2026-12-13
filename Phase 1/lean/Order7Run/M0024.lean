import Order7Split
import Order7Run.M0021

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t574 : nodeE 9 [3, 998, 344020, 122864264] [2, 760, 288800, 109744000] [2, 3, 3, 2, 0, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t577 : nodeE 8 [3, 1032, 363672, 131393232] [3, 1032, 362784, 129867648] [1, 4, 2, 0, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t580 : nodeE 8 [3, 1034, 367348, 134213336] [3, 1066, 382436, 138396616] [3, 1, 3, 0, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t582 : nodeE 9 [3, 1002, 350964, 127913688] [3, 1032, 362784, 129867648] [3, 1, 2, 3, 0, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t584 : nodeE 8 [2, 762, 293364, 114089688] [2, 760, 288800, 109744000] [2, 2, 3, 0, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t587 : nodeE 7 [3, 1104, 410328, 154091376] [4, 1372, 476072, 167049232] [0, 4, 0, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t590 : nodeE 9 [4, 1270, 418004, 142987912] [3, 1064, 378328, 134875376] [2, 4, 3, 0, 1, 3, 2, 2, 2] = true :=
  by decide +kernel

theorem t593 : nodeE 8 [3, 1032, 363672, 131393232] [3, 1064, 378328, 134875376] [2, 4, 0, 1, 3, 2, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
