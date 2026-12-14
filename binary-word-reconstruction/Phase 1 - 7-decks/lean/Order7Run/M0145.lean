import Order7Split
import Order7Run.M0080
import Order7Run.M0081
import Order7Run.M0142

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1863 : nodeE 7 [6, 2438, 1058044, 488572136] [4, 1936, 938960, 456330688] [4, 3, 3, 2, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2438, 1058044, 488572136], [6, 2480, 1086928, 496577984], [0, 4, 3, 3, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1862, trivial⟩

theorem t1866 : nodeE 7 [5, 2168, 987736, 471268592] [5, 2242, 1032596, 484983304] [1, 4, 3, 2, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2440, 1061720, 491392240], [5, 2242, 1032596, 484983304], [3, 1, 4, 3, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1865, trivial⟩

theorem t1868 : nodeE 7 [5, 2168, 987736, 471268592] [4, 1936, 938960, 456330688] [2, 4, 3, 2, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([5, 2168, 987736, 471268592], [5, 2208, 1012944, 476454336], [1, 2, 4, 3, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1867, trivial⟩

theorem t1872 : nodeE 7 [5, 2170, 991844, 474789832] [5, 2278, 1055924, 496332376] [3, 1, 4, 2, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2442, 1065828, 494913480], [5, 2278, 1055924, 496332376], [3, 3, 1, 4, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1871, trivial⟩

theorem t1874 : nodeE 7 [6, 2476, 1085480, 503442448] [5, 2278, 1055924, 496332376] [4, 1, 4, 2, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2476, 1085480, 503442448], [6, 2550, 1129908, 516456024], [1, 4, 1, 4, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1873, trivial⟩

theorem t1877 : nodeE 8 [4, 1864, 898208, 446137216] [4, 1936, 938960, 456330688] [2, 2, 2, 4, 2, 0, 0, 4] = true :=
  nodeE_split 8 (by decide) [([4, 1864, 898208, 446137216], [4, 1936, 938960, 456330688], [2, 2, 2, 2, 4, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1876, trivial⟩

theorem t1882 : nodeE 6 [5, 2206, 1015172, 486138904] [4, 1936, 938960, 456330688] [3, 4, 2, 0, 0, 4] = true :=
  nodeE_split 6 (by decide) [([5, 2206, 1015172, 486138904], [6, 2548, 1126232, 513635920], [0, 3, 4, 2, 0, 0, 4])]
    (by decide +kernel) ⟨t1881, trivial⟩

theorem t1886 : nodeE 7 [6, 2478, 1090044, 507788136] [5, 2316, 1083360, 511202688] [4, 3, 1, 3, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([7, 2750, 1164028, 527911784], [5, 2316, 1083360, 511202688], [3, 4, 3, 1, 3, 0, 0, 4])]
    (by decide +kernel) ⟨t1885, trivial⟩

theorem t1889 : nodeE 7 [5, 2208, 1019736, 490484592] [5, 2316, 1083360, 511202688] [2, 4, 1, 3, 0, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2480, 1093720, 510608240], [5, 2316, 1083360, 511202688], [3, 2, 4, 1, 3, 0, 0, 4])]
    (by decide +kernel) ⟨t1888, trivial⟩

end SevenDeck.Order7.Run
