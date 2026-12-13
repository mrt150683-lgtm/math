import Order7Split
import Order7Run.M0036

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t908 : nodeE 9 [4, 1394, 524236, 212032520] [3, 1222, 502244, 208355128] [3, 2, 3, 3, 0, 2, 1, 3, 2] = true :=
  by decide +kernel

theorem t911 : nodeE 7 [4, 1460, 560272, 226861136] [3, 1222, 502244, 208355128] [4, 3, 0, 2, 1, 3, 2] = true :=
  by decide +kernel

theorem t913 : nodeE 8 [4, 1462, 563948, 229681240] [4, 1528, 595880, 237007744] [3, 1, 4, 0, 2, 1, 3, 2] = true :=
  by decide +kernel

theorem t915 : nodeE 8 [3, 1190, 489964, 209557592] [4, 1494, 576228, 228478776] [1, 2, 4, 0, 2, 1, 3, 2] = true :=
  by decide +kernel

theorem t919 : nodeE 8 [3, 1084, 423656, 178330480] [3, 1184, 474808, 193484816] [3, 3, 1, 1, 2, 1, 3, 2] = true :=
  by decide +kernel

theorem t921 : nodeE 8 [3, 1118, 443308, 186859448] [3, 1184, 474808, 193484816] [2, 4, 1, 1, 2, 1, 3, 2] = true :=
  by decide +kernel

theorem t924 : nodeE 8 [1, 506, 256036, 129554216] [2, 842, 357844, 153483128] [2, 2, 2, 1, 2, 1, 3, 2] = true :=
  by decide +kernel

theorem t926 : nodeE 7 [1, 506, 256036, 129554216] [3, 1148, 451480, 182135744] [1, 2, 1, 2, 1, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
