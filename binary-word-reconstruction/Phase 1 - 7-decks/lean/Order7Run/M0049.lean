import Order7Split
import Order7Run.M0046

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1147 : nodeE 8 [5, 2004, 844776, 373677840] [5, 2006, 847420, 374105768] [1, 4, 1, 1, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1150 : nodeE 8 [4, 1664, 731488, 336496256] [4, 1698, 750108, 342633048] [3, 1, 2, 1, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1152 : nodeE 9 [3, 1392, 657504, 316372608] [4, 1632, 714072, 327804432] [1, 2, 2, 2, 1, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1156 : nodeE 8 [4, 1734, 774468, 356374296] [5, 2004, 843744, 371285664] [2, 0, 3, 1, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1160 : nodeE 8 [4, 1664, 731488, 336496256] [4, 1696, 746000, 339111808] [3, 2, 0, 2, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1162 : nodeE 7 [4, 1698, 751140, 345025224] [4, 1696, 746000, 339111808] [3, 0, 2, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1164 : nodeE 8 [4, 1664, 731488, 336496256] [5, 1966, 816308, 356415352] [3, 0, 1, 2, 4, 2, 0, 3] = true :=
  by decide +kernel

theorem t1170 : nodeE 8 [6, 2422, 1017548, 445206040] [5, 2124, 938856, 427408080] [1, 3, 3, 4, 0, 3, 0, 3] = true :=
  by decide +kernel

theorem t1172 : nodeE 7 [5, 2116, 923912, 416553424] [4, 1852, 864872, 407284432] [2, 3, 4, 0, 3, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
