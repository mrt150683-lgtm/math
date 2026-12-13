import Order7Split

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t53 : nodeE 6 [4, 1484, 554728, 208963376] [1, 506, 256036, 129554216] [4, 3, 3, 2, 1, 2] = true :=
  by decide +kernel

theorem t55 : nodeE 7 [3, 1180, 465200, 183832000] [1, 506, 256036, 129554216] [2, 2, 4, 3, 2, 1, 2] = true :=
  by decide +kernel

theorem t57 : nodeE 8 [4, 1522, 582164, 223833688] [4, 1390, 517292, 206983096] [1, 0, 3, 4, 3, 2, 1, 2] = true :=
  by decide +kernel

theorem t62 : nodeE 7 [3, 1146, 446436, 176828616] [1, 506, 256036, 129554216] [3, 2, 2, 4, 2, 1, 2] = true :=
  by decide +kernel

theorem t64 : nodeE 7 [3, 1182, 469764, 188177688] [1, 506, 256036, 129554216] [2, 3, 2, 4, 2, 1, 2] = true :=
  by decide +kernel

theorem t65 : nodeE 7 [3, 1182, 469764, 188177688] [2, 812, 349672, 158206832] [1, 3, 2, 4, 2, 1, 2] = true :=
  by decide +kernel

theorem t67 : nodeE 6 [4, 1524, 586728, 228179376] [1, 506, 256036, 129554216] [4, 2, 4, 2, 1, 2] = true :=
  by decide +kernel

theorem t69 : nodeE 7 [5, 1832, 684472, 260353232] [3, 1190, 489964, 209557592] [4, 0, 3, 4, 2, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
