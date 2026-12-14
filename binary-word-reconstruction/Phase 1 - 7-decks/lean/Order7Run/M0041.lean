import Order7Split
import Order7Run.M0038

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t954 : nodeE 7 [3, 1190, 489964, 209557592] [5, 1832, 684472, 260353232] [0, 4, 1, 0, 2, 3, 2] = true :=
  by decide +kernel

theorem t957 : nodeE 7 [1, 506, 256036, 129554216] [3, 1182, 469764, 188177688] [2, 1, 2, 0, 2, 3, 2] = true :=
  by decide +kernel

theorem t958 : nodeE 7 [2, 812, 349672, 158206832] [3, 1182, 469764, 188177688] [3, 1, 2, 0, 2, 3, 2] = true :=
  by decide +kernel

theorem t960 : nodeE 7 [1, 506, 256036, 129554216] [3, 1146, 446436, 176828616] [1, 2, 2, 0, 2, 3, 2] = true :=
  by decide +kernel

theorem t962 : nodeE 6 [1, 506, 256036, 129554216] [4, 1524, 586728, 228179376] [0, 2, 0, 2, 3, 2] = true :=
  by decide +kernel

theorem t965 : nodeE 8 [4, 1390, 517292, 206983096] [4, 1522, 582164, 223833688] [3, 4, 1, 0, 1, 2, 3, 2] = true :=
  by decide +kernel

theorem t968 : nodeE 7 [1, 506, 256036, 129554216] [3, 1180, 465200, 183832000] [2, 2, 0, 1, 2, 3, 2] = true :=
  by decide +kernel

theorem t971 : nodeE 6 [1, 506, 256036, 129554216] [4, 1484, 554728, 208963376] [0, 1, 1, 2, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
