import Order7Split
import Order7Run.M0047

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1174 : nodeE 8 [6, 2458, 1040876, 456555112] [5, 2158, 958508, 435937048] [2, 1, 4, 4, 0, 3, 0, 3] = true :=
  by decide +kernel

theorem t1176 : nodeE 7 [6, 2458, 1040876, 456555112] [6, 2464, 1052144, 464589664] [0, 4, 4, 0, 3, 0, 3] = true :=
  by decide +kernel

theorem t1180 : nodeE 7 [5, 1968, 822384, 364114656] [3, 1432, 688472, 333196432] [4, 3, 2, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1182 : nodeE 8 [4, 1698, 752076, 346811112] [3, 1432, 688472, 333196432] [2, 2, 4, 2, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1184 : nodeE 8 [5, 2004, 845712, 375463728] [5, 1976, 836440, 373443728] [0, 3, 4, 2, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1188 : nodeE 7 [5, 2006, 849820, 378984968] [4, 1774, 805436, 373198120] [4, 1, 3, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1190 : nodeE 8 [4, 1666, 736532, 341803384] [3, 1432, 688472, 333196432] [3, 2, 2, 3, 1, 3, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
