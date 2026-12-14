import Order7Split
import Order7Run.M0039
import Order7Run.M0040
import Order7Run.M0113

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t914 : nodeE 7 [3, 1190, 489964, 209557592] [4, 1528, 595880, 237007744] [1, 4, 0, 2, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1462, 563948, 229681240], [4, 1528, 595880, 237007744], [3, 1, 4, 0, 2, 1, 3, 2])]
    (by decide +kernel) ⟨t913, trivial⟩

theorem t916 : nodeE 7 [3, 1190, 489964, 209557592] [3, 1222, 502244, 208355128] [2, 4, 0, 2, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1190, 489964, 209557592], [4, 1494, 576228, 228478776], [1, 2, 4, 0, 2, 1, 3, 2])]
    (by decide +kernel) ⟨t915, trivial⟩

theorem t920 : nodeE 7 [2, 812, 349672, 158206832] [3, 1184, 474808, 193484816] [3, 1, 1, 2, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1084, 423656, 178330480], [3, 1184, 474808, 193484816], [3, 3, 1, 1, 2, 1, 3, 2])]
    (by decide +kernel) ⟨t919, trivial⟩

theorem t922 : nodeE 7 [3, 1118, 443308, 186859448] [3, 1184, 474808, 193484816] [4, 1, 1, 2, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1118, 443308, 186859448], [3, 1184, 474808, 193484816], [2, 4, 1, 1, 2, 1, 3, 2])]
    (by decide +kernel) ⟨t921, trivial⟩

theorem t925 : nodeE 7 [1, 506, 256036, 129554216] [2, 842, 357844, 153483128] [2, 2, 1, 2, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([1, 506, 256036, 129554216], [2, 842, 357844, 153483128], [2, 2, 2, 1, 2, 1, 3, 2])]
    (by decide +kernel) ⟨t924, trivial⟩

theorem t931 : nodeE 7 [1, 506, 256036, 129554216] [3, 1146, 447372, 178614504] [2, 0, 2, 2, 1, 3, 2] = true :=
  nodeE_split 7 (by decide) [([2, 778, 330020, 149677864], [3, 1146, 447372, 178614504], [3, 2, 0, 2, 2, 1, 3, 2])]
    (by decide +kernel) ⟨t930, trivial⟩

theorem t936 : nodeE 6 [2, 926, 432436, 203642216] [5, 1906, 736172, 288358504] [0, 0, 3, 1, 3, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1232, 526072, 232294832], [5, 1906, 736172, 288358504], [3, 0, 0, 3, 1, 3, 2])]
    (by decide +kernel) ⟨t935, trivial⟩

theorem t942 : nodeE 7 [4, 1496, 583600, 238210208] [4, 1600, 641600, 257920000] [3, 4, 0, 0, 2, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1768, 657584, 258333856], [4, 1600, 641600, 257920000], [3, 3, 4, 0, 0, 2, 3, 2])]
    (by decide +kernel) ⟨t941, trivial⟩

theorem t944 : nodeE 7 [5, 1802, 677236, 266862824] [4, 1600, 641600, 257920000] [4, 4, 0, 0, 2, 3, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1802, 677236, 266862824], [5, 1872, 715584, 278043648], [1, 4, 4, 0, 0, 2, 3, 2])]
    (by decide +kernel) ⟨t943, trivial⟩

end SevenDeck.Order7.Run
