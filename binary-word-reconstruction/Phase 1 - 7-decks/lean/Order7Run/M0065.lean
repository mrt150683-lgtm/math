import Order7Split
import Order7Run.M0062

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1500 : nodeE 9 [3, 1172, 506704, 236892608] [2, 968, 469480, 228165344] [3, 2, 2, 2, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1502 : nodeE 9 [3, 1204, 523088, 243192256] [4, 1448, 584680, 255813344] [0, 3, 2, 2, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1505 : nodeE 8 [3, 1238, 542740, 251721224] [3, 1240, 543464, 248288992] [1, 3, 2, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1508 : nodeE 8 [3, 1274, 566068, 263070296] [4, 1580, 656752, 285470576] [2, 0, 3, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1510 : nodeE 8 [3, 1274, 566068, 263070296] [4, 1546, 637100, 276941608] [1, 1, 3, 3, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1514 : nodeE 9 [5, 1824, 725088, 311888256] [4, 1652, 703408, 308168720] [3, 3, 2, 0, 4, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1517 : nodeE 8 [4, 1618, 687140, 306593224] [5, 1924, 777392, 328292368] [1, 3, 0, 4, 2, 1, 1, 3] = true :=
  by decide +kernel

theorem t1520 : nodeE 8 [3, 1312, 593504, 277940608] [4, 1616, 680080, 296819648] [2, 1, 1, 4, 2, 1, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
