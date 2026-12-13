import Order7Split
import Order7Run.M0003
import Order7Run.M0004
import Order7Run.M0087

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t72 : nodeE 7 [3, 1220, 497200, 203048000] [2, 848, 373000, 169555904] [2, 1, 3, 4, 2, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1220, 497200, 203048000], [3, 1120, 446984, 189679552], [1, 2, 1, 3, 4, 2, 1, 2])]
    (by decide +kernel) ⟨t71, trivial⟩

theorem t76 : nodeE 7 [3, 1220, 497200, 203048000] [3, 1118, 443308, 186859448] [0, 2, 3, 4, 2, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1220, 497200, 203048000], [3, 1118, 443308, 186859448], [2, 0, 2, 3, 4, 2, 1, 2])]
    (by decide +kernel) ⟨t75, trivial⟩

theorem t80 : nodeE 7 [4, 1600, 641600, 257920000] [5, 1802, 677236, 266862824] [0, 0, 4, 4, 2, 1, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1872, 715584, 278043648], [5, 1802, 677236, 266862824], [3, 0, 0, 4, 4, 2, 1, 2])]
    (by decide +kernel) ⟨t79, trivial⟩

theorem t82 : nodeE 7 [4, 1600, 641600, 257920000] [4, 1496, 583600, 238210208] [1, 0, 4, 4, 2, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1600, 641600, 257920000], [5, 1768, 657584, 258333856], [1, 1, 0, 4, 4, 2, 1, 2])]
    (by decide +kernel) ⟨t81, trivial⟩

theorem t88 : nodeE 6 [5, 1906, 736172, 288358504] [2, 926, 432436, 203642216] [4, 4, 1, 3, 1, 2] = true :=
  nodeE_split 6 (by decide) [([5, 1906, 736172, 288358504], [3, 1232, 526072, 232294832], [1, 4, 4, 1, 3, 1, 2])]
    (by decide +kernel) ⟨t87, trivial⟩

theorem t93 : nodeE 7 [3, 1146, 447372, 178614504] [1, 506, 256036, 129554216] [2, 4, 2, 2, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1146, 447372, 178614504], [2, 778, 330020, 149677864], [1, 2, 4, 2, 2, 3, 1, 2])]
    (by decide +kernel) ⟨t92, trivial⟩

theorem t97 : nodeE 7 [2, 842, 357844, 153483128] [1, 506, 256036, 129554216] [2, 2, 3, 2, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([2, 842, 357844, 153483128], [1, 506, 256036, 129554216], [2, 2, 2, 3, 2, 3, 1, 2])]
    (by decide +kernel) ⟨t96, trivial⟩

theorem t101 : nodeE 7 [3, 1184, 474808, 193484816] [3, 1118, 443308, 186859448] [0, 3, 3, 2, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1184, 474808, 193484816], [3, 1118, 443308, 186859448], [2, 0, 3, 3, 2, 3, 1, 2])]
    (by decide +kernel) ⟨t100, trivial⟩

theorem t103 : nodeE 7 [3, 1184, 474808, 193484816] [2, 812, 349672, 158206832] [1, 3, 3, 2, 3, 1, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1184, 474808, 193484816], [3, 1084, 423656, 178330480], [1, 1, 3, 3, 2, 3, 1, 2])]
    (by decide +kernel) ⟨t102, trivial⟩

end SevenDeck.Order7.Run
