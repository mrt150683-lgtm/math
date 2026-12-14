import Order7Split
import Order7Run.M0025
import Order7Run.M0026
import Order7Run.M0103

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t604 : nodeE 7 [2, 726, 270036, 102740616] [2, 722, 261364, 94873688] [3, 1, 1, 3, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([2, 726, 270036, 102740616], [3, 994, 335348, 114997336], [1, 3, 1, 1, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t603, trivial⟩

theorem t608 : nodeE 7 [1, 420, 176400, 74088000] [3, 992, 331672, 112177232] [0, 2, 1, 3, 2, 2, 2] = true :=
  nodeE_split 7 (by decide) [([2, 692, 250384, 94211648], [3, 992, 331672, 112177232], [3, 0, 2, 1, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t607, trivial⟩

theorem t613 : nodeE 6 [1, 420, 176400, 74088000] [2, 684, 233928, 80003376] [0, 2, 3, 2, 2, 2] = true :=
  nodeE_split 6 (by decide) [([1, 420, 176400, 74088000], [3, 990, 327564, 108655992], [1, 0, 2, 3, 2, 2, 2])]
    (by decide +kernel) ⟨t612, trivial⟩

theorem t617 : nodeE 6 [2, 840, 352800, 148176000] [4, 1444, 522728, 189747376] [0, 0, 4, 2, 2, 2] = true :=
  nodeE_split 6 (by decide) [([2, 840, 352800, 148176000], [4, 1444, 522728, 189747376], [2, 0, 0, 4, 2, 2, 2])]
    (by decide +kernel) ⟨t616, trivial⟩

theorem t622 : nodeE 6 [3, 1146, 447372, 178614504] [3, 1220, 497200, 203048000] [4, 1, 0, 3, 2, 2] = true :=
  nodeE_split 6 (by decide) [([5, 1758, 634644, 235919736], [3, 1220, 497200, 203048000], [4, 4, 1, 0, 3, 2, 2])]
    (by decide +kernel) ⟨t621, trivial⟩

theorem t625 : nodeE 6 [1, 462, 213444, 98611128] [2, 840, 352800, 148176000] [2, 2, 0, 3, 2, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1074, 400716, 155916360], [2, 840, 352800, 148176000], [4, 2, 2, 0, 3, 2, 2])]
    (by decide +kernel) ⟨t624, trivial⟩

theorem t627 : nodeE 8 [3, 1076, 404392, 158736464] [2, 840, 352800, 148176000] [3, 2, 3, 2, 0, 3, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 1076, 404392, 158736464], [2, 840, 352800, 148176000], [2, 3, 2, 3, 2, 0, 3, 2, 2])]
    (by decide +kernel) ⟨t626, trivial⟩

theorem t631 : nodeE 7 [3, 1110, 424044, 167265432] [2, 840, 352800, 148176000] [3, 3, 2, 0, 3, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1110, 424044, 167265432], [3, 1112, 426784, 168299648], [1, 3, 3, 2, 0, 3, 2, 2])]
    (by decide +kernel) ⟨t630, trivial⟩

end SevenDeck.Order7.Run
