import Order7Split
import Order7Run.M0078

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1873 : nodeE 8 [6, 2476, 1085480, 503442448] [6, 2550, 1129908, 516456024] [1, 4, 1, 4, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1876 : nodeE 9 [4, 1864, 898208, 446137216] [4, 1936, 938960, 456330688] [2, 2, 2, 2, 4, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1879 : nodeE 7 [4, 1864, 898208, 446137216] [5, 2242, 1032596, 484983304] [1, 2, 4, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1881 : nodeE 7 [5, 2206, 1015172, 486138904] [6, 2548, 1126232, 513635920] [0, 3, 4, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1885 : nodeE 8 [7, 2750, 1164028, 527911784] [5, 2316, 1083360, 511202688] [3, 4, 3, 1, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1888 : nodeE 8 [6, 2480, 1093720, 510608240] [5, 2316, 1083360, 511202688] [3, 2, 4, 1, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1890 : nodeE 8 [6, 2514, 1113372, 519137208] [6, 2588, 1157344, 531326336] [1, 3, 4, 1, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1894 : nodeE 8 [7, 2680, 1121048, 508033744] [5, 2278, 1055924, 496332376] [4, 4, 1, 2, 3, 0, 0, 4] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
