import Order7Split
import Order7Run.M0016
import Order7Run.M0017
import Order7Run.M0097

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t390 : nodeE 7 [4, 1452, 540072, 205481232] [3, 1146, 447372, 178614504] [4, 0, 2, 4, 1, 2, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1452, 540072, 205481232], [4, 1418, 521356, 198738152], [1, 4, 0, 2, 4, 1, 2, 2])]
    (by decide +kernel) ⟨t389, trivial⟩

theorem t393 : nodeE 7 [2, 840, 352800, 148176000] [3, 1110, 424044, 167265432] [1, 1, 2, 4, 1, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1112, 426784, 168299648], [3, 1110, 424044, 167265432], [3, 1, 1, 2, 4, 1, 2, 2])]
    (by decide +kernel) ⟨t392, trivial⟩

theorem t395 : nodeE 8 [2, 840, 352800, 148176000] [3, 1076, 404392, 158736464] [1, 2, 1, 2, 4, 1, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 840, 352800, 148176000], [3, 1076, 404392, 158736464], [2, 1, 2, 1, 2, 4, 1, 2, 2])]
    (by decide +kernel) ⟨t394, trivial⟩

theorem t400 : nodeE 6 [2, 840, 352800, 148176000] [1, 462, 213444, 98611128] [2, 2, 4, 1, 2, 2] = true :=
  nodeE_split 6 (by decide) [([2, 840, 352800, 148176000], [3, 1074, 400716, 155916360], [0, 2, 2, 4, 1, 2, 2])]
    (by decide +kernel) ⟨t399, trivial⟩

theorem t403 : nodeE 6 [3, 1220, 497200, 203048000] [3, 1146, 447372, 178614504] [0, 3, 4, 1, 2, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1220, 497200, 203048000], [5, 1758, 634644, 235919736], [0, 0, 3, 4, 1, 2, 2])]
    (by decide +kernel) ⟨t402, trivial⟩

theorem t408 : nodeE 6 [4, 1444, 522728, 189747376] [2, 840, 352800, 148176000] [4, 4, 0, 2, 2, 2] = true :=
  nodeE_split 6 (by decide) [([4, 1444, 522728, 189747376], [2, 840, 352800, 148176000], [2, 4, 4, 0, 2, 2, 2])]
    (by decide +kernel) ⟨t407, trivial⟩

theorem t412 : nodeE 6 [2, 684, 233928, 80003376] [1, 420, 176400, 74088000] [4, 2, 1, 2, 2, 2] = true :=
  nodeE_split 6 (by decide) [([3, 990, 327564, 108655992], [1, 420, 176400, 74088000], [3, 4, 2, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t411, trivial⟩

theorem t415 : nodeE 7 [3, 992, 331672, 112177232] [1, 420, 176400, 74088000] [4, 2, 3, 1, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 992, 331672, 112177232], [2, 692, 250384, 94211648], [1, 4, 2, 3, 1, 2, 2, 2])]
    (by decide +kernel) ⟨t414, trivial⟩

end SevenDeck.Order7.Run
