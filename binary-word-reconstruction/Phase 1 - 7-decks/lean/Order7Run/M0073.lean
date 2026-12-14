import Order7Split
import Order7Run.M0070

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1692 : nodeE 8 [6, 2240, 896368, 384238304] [5, 2106, 897636, 387474216] [3, 4, 3, 0, 0, 3, 1, 3] = true :=
  by decide +kernel

theorem t1695 : nodeE 7 [5, 2004, 845712, 375463728] [5, 2106, 897636, 387474216] [3, 4, 0, 0, 3, 1, 3] = true :=
  by decide +kernel

theorem t1696 : nodeE 7 [4, 1698, 752076, 346811112] [5, 2106, 897636, 387474216] [2, 4, 0, 0, 3, 1, 3] = true :=
  by decide +kernel

theorem t1699 : nodeE 7 [3, 1320, 611784, 295460352] [4, 1726, 753236, 332602216] [3, 2, 1, 0, 3, 1, 3] = true :=
  by decide +kernel

theorem t1701 : nodeE 6 [3, 1356, 635112, 306809424] [4, 1726, 753236, 332602216] [3, 1, 0, 3, 1, 3] = true :=
  by decide +kernel

theorem t1703 : nodeE 6 [2, 1014, 518148, 266807736] [5, 2030, 842764, 357733592] [0, 2, 0, 3, 1, 3] = true :=
  by decide +kernel

theorem t1706 : nodeE 5 [2, 1014, 518148, 266807736] [4, 1686, 721236, 313386216] [0, 1, 3, 1, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
