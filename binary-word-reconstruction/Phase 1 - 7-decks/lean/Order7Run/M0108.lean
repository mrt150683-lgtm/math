import Order7Split
import Order7Run.M0028
import Order7Run.M0029
import Order7Run.M0030
import Order7Run.M0105

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t670 : nodeE 7 [3, 1146, 447372, 178614504] [3, 1180, 465200, 183832000] [2, 4, 0, 1, 3, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1146, 447372, 178614504], [3, 1180, 465200, 183832000], [2, 2, 4, 0, 1, 3, 2, 2])]
    (by decide +kernel) ⟨t669, trivial⟩

theorem t675 : nodeE 7 [3, 1074, 400716, 155916360] [3, 1142, 437764, 168961688] [4, 1, 1, 1, 3, 2, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1346, 474700, 176040008], [3, 1142, 437764, 168961688], [3, 4, 1, 1, 1, 3, 2, 2])]
    (by decide +kernel) ⟨t674, trivial⟩

theorem t678 : nodeE 10 [3, 974, 345028, 132558776] [2, 800, 320800, 128960000] [2, 3, 3, 2, 2, 1, 1, 3, 2, 2] = true :=
  nodeE_split 10 (by decide) [([3, 974, 345028, 132558776], [2, 800, 320800, 128960000], [2, 2, 3, 3, 2, 2, 1, 1, 3, 2, 2])]
    (by decide +kernel) ⟨t677, trivial⟩

theorem t683 : nodeE 8 [2, 768, 307080, 127263744] [2, 800, 320800, 128960000] [2, 3, 2, 1, 1, 3, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 768, 307080, 127263744], [2, 800, 320800, 128960000], [2, 2, 3, 2, 1, 1, 3, 2, 2])]
    (by decide +kernel) ⟨t682, trivial⟩

theorem t687 : nodeE 7 [2, 804, 330408, 138612816] [3, 1106, 414436, 157612616] [1, 3, 1, 1, 3, 2, 2] = true :=
  nodeE_split 7 (by decide) [([2, 804, 330408, 138612816], [3, 1106, 414436, 157612616], [2, 1, 3, 1, 1, 3, 2, 2])]
    (by decide +kernel) ⟨t686, trivial⟩

theorem t692 : nodeE 7 [1, 462, 213444, 98611128] [3, 1104, 410328, 154091376] [2, 0, 2, 1, 3, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1006, 361412, 138858424], [3, 1104, 410328, 154091376], [4, 2, 0, 2, 1, 3, 2, 2])]
    (by decide +kernel) ⟨t691, trivial⟩

theorem t694 : nodeE 7 [2, 768, 307080, 127263744] [3, 1104, 410328, 154091376] [3, 0, 2, 1, 3, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1040, 381064, 147387392], [3, 1104, 410328, 154091376], [3, 3, 0, 2, 1, 3, 2, 2])]
    (by decide +kernel) ⟨t693, trivial⟩

theorem t697 : nodeE 8 [2, 734, 287428, 118734776] [3, 1068, 387000, 142742304] [3, 1, 1, 2, 1, 3, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 974, 345028, 132558776], [3, 1068, 387000, 142742304], [3, 3, 1, 1, 2, 1, 3, 2, 2])]
    (by decide +kernel) ⟨t696, trivial⟩

theorem t704 : nodeE 7 [3, 1074, 400716, 155916360] [4, 1444, 522728, 189747376] [4, 0, 0, 2, 3, 2, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1618, 548684, 196163656], [4, 1444, 522728, 189747376], [4, 4, 0, 0, 2, 3, 2, 2])]
    (by decide +kernel) ⟨t703, trivial⟩

theorem t707 : nodeE 7 [1, 462, 213444, 98611128] [3, 1102, 405764, 149745688] [2, 1, 0, 2, 3, 2, 2] = true :=
  nodeE_split 7 (by decide) [([2, 734, 287428, 118734776], [3, 1102, 405764, 149745688], [3, 2, 1, 0, 2, 3, 2, 2])]
    (by decide +kernel) ⟨t706, trivial⟩

end SevenDeck.Order7.Run
