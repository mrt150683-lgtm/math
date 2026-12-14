import Order7Split
import Order7Run.M0080

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1917 : nodeE 7 [6, 2592, 1172808, 553223520] [6, 2696, 1227760, 566074688] [3, 3, 0, 4, 0, 0, 4] = true :=
  by decide +kernel

theorem t1918 : nodeE 7 [5, 2286, 1079172, 524570904] [6, 2696, 1227760, 566074688] [2, 3, 0, 4, 0, 0, 4] = true :=
  by decide +kernel

theorem t1920 : nodeE 7 [6, 2628, 1196136, 564572592] [8, 3308, 1415032, 623379920] [0, 4, 0, 4, 0, 0, 4] = true :=
  by decide +kernel

theorem t1923 : nodeE 7 [5, 2250, 1055844, 513221832] [6, 2658, 1200324, 551204376] [3, 1, 1, 4, 0, 0, 4] = true :=
  by decide +kernel

theorem t1925 : nodeE 6 [4, 1944, 962208, 484569216] [5, 2316, 1083360, 511202688] [2, 1, 4, 0, 0, 4] = true :=
  by decide +kernel

theorem t1929 : nodeE 8 [7, 2746, 1155356, 520044856] [5, 2314, 1078316, 505895560] [3, 3, 4, 3, 0, 1, 0, 4] = true :=
  by decide +kernel

theorem t1931 : nodeE 8 [7, 2780, 1175008, 528573824] [6, 2586, 1152300, 526019208] [1, 4, 4, 3, 0, 1, 0, 4] = true :=
  by decide +kernel

theorem t1935 : nodeE 8 [6, 2476, 1085480, 503442448] [5, 2314, 1078316, 505895560] [2, 4, 2, 4, 0, 1, 0, 4] = true :=
  by decide +kernel

theorem t1938 : nodeE 8 [6, 2478, 1089156, 506262552] [5, 2314, 1078316, 505895560] [3, 2, 3, 4, 0, 1, 0, 4] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
