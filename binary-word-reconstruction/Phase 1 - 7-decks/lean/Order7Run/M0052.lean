import Order7Split
import Order7Run.M0049

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1209 : nodeE 8 [4, 1774, 806948, 376551736] [5, 2046, 879420, 393321768] [1, 2, 1, 4, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1212 : nodeE 7 [4, 1774, 806948, 376551736] [5, 2044, 875744, 390501664] [0, 2, 4, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1216 : nodeE 8 [6, 2276, 919696, 395587376] [4, 1772, 800872, 368852432] [3, 3, 4, 0, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1218 : nodeE 8 [6, 2310, 939348, 404116344] [5, 2044, 874856, 388976080] [1, 4, 4, 0, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1222 : nodeE 8 [4, 1626, 705420, 324112968] [3, 1392, 656472, 313980432] [2, 4, 2, 1, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1224 : nodeE 7 [3, 1320, 611784, 295460352] [3, 1392, 656472, 313980432] [3, 2, 1, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1226 : nodeE 9 [4, 1596, 692712, 320633424] [3, 1392, 656472, 313980432] [3, 2, 2, 3, 1, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1228 : nodeE 8 [4, 1628, 709096, 326933072] [3, 1392, 656472, 313980432] [3, 2, 3, 1, 2, 3, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
