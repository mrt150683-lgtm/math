import Order7Split
import Order7Run.M0051

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1253 : nodeE 7 [2, 1014, 518148, 266807736] [2, 1012, 512072, 259108432] [2, 2, 2, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1256 : nodeE 7 [3, 1394, 662548, 321679736] [4, 1696, 746000, 339111808] [2, 0, 3, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1257 : nodeE 7 [3, 1394, 662548, 321679736] [5, 2002, 839636, 367764424] [1, 0, 3, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1261 : nodeE 8 [6, 2318, 955804, 418324616] [5, 2114, 917836, 408854120] [3, 4, 1, 0, 3, 3, 0, 3] = true :=
  by decide +kernel

theorem t1264 : nodeE 8 [4, 1706, 768532, 361019384] [4, 1772, 800872, 368852432] [3, 2, 2, 0, 3, 3, 0, 3] = true :=
  by decide +kernel

theorem t1266 : nodeE 7 [4, 1740, 788184, 369548352] [4, 1772, 800872, 368852432] [3, 2, 0, 3, 3, 0, 3] = true :=
  by decide +kernel

theorem t1268 : nodeE 7 [4, 1776, 811512, 380897424] [6, 2384, 988144, 426157664] [0, 3, 0, 3, 3, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
