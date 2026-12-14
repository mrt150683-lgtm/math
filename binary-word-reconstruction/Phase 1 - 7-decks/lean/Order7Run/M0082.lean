import Order7Split
import Order7Run.M0079

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1897 : nodeE 9 [5, 2070, 937044, 452957832] [4, 1936, 938960, 456330688] [3, 2, 3, 2, 2, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1899 : nodeE 8 [5, 2102, 953428, 459257480] [4, 1936, 938960, 456330688] [3, 3, 2, 2, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1901 : nodeE 7 [5, 2136, 973080, 467786448] [4, 1936, 938960, 456330688] [4, 2, 2, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1903 : nodeE 7 [4, 1866, 902772, 450482904] [4, 1936, 938960, 456330688] [2, 3, 2, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1904 : nodeE 7 [4, 1866, 902772, 450482904] [5, 2242, 1032596, 484983304] [1, 3, 2, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1907 : nodeE 8 [7, 2754, 1171812, 534253128] [6, 2620, 1172888, 536334064] [4, 3, 0, 3, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1910 : nodeE 7 [4, 1904, 930208, 465353216] [5, 2278, 1055924, 496332376] [2, 1, 3, 3, 0, 0, 4] = true :=
  by decide +kernel

theorem t1914 : nodeE 8 [7, 2828, 1223464, 561998096] [6, 2696, 1227760, 566074688] [3, 4, 2, 0, 4, 0, 0, 4] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
