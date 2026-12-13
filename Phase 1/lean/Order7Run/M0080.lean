import Order7Split
import Order7Run.M0077

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1850 : nodeE 8 [7, 2672, 1104592, 493825472] [4, 1936, 938960, 456330688] [3, 4, 4, 2, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1854 : nodeE 8 [7, 2640, 1089048, 488817744] [4, 1936, 938960, 456330688] [4, 4, 2, 3, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1857 : nodeE 8 [5, 2098, 944756, 451390552] [4, 1936, 938960, 456330688] [3, 2, 3, 3, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1859 : nodeE 8 [6, 2404, 1038392, 480043168] [4, 1936, 938960, 456330688] [3, 3, 3, 3, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1860 : nodeE 8 [5, 2132, 964408, 459919520] [4, 1936, 938960, 456330688] [2, 3, 3, 3, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1862 : nodeE 8 [6, 2438, 1058044, 488572136] [6, 2480, 1086928, 496577984] [0, 4, 3, 3, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1865 : nodeE 8 [6, 2440, 1061720, 491392240] [5, 2242, 1032596, 484983304] [3, 1, 4, 3, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1867 : nodeE 8 [5, 2168, 987736, 471268592] [5, 2208, 1012944, 476454336] [1, 2, 4, 3, 2, 0, 0, 4] = true :=
  by decide +kernel

theorem t1871 : nodeE 8 [6, 2442, 1065828, 494913480] [5, 2278, 1055924, 496332376] [3, 3, 1, 4, 2, 0, 0, 4] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
