import Order7Split
import Order7Run.M0012
import Order7Run.M0013
import Order7Run.M0014
import Order7Run.M0095

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t314 : nodeE 6 [2, 760, 288800, 109744000] [1, 462, 213444, 98611128] [2, 4, 2, 1, 2, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1066, 382436, 138396616], [1, 462, 213444, 98611128], [3, 2, 4, 2, 1, 2, 2])]
    (by decide +kernel) ⟨t313, trivial⟩

theorem t316 : nodeE 7 [3, 1102, 405764, 149745688] [1, 462, 213444, 98611128] [2, 3, 4, 2, 1, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1102, 405764, 149745688], [2, 734, 287428, 118734776], [1, 2, 3, 4, 2, 1, 2, 2])]
    (by decide +kernel) ⟨t315, trivial⟩

theorem t320 : nodeE 7 [4, 1444, 522728, 189747376] [3, 1074, 400716, 155916360] [0, 4, 4, 2, 1, 2, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1444, 522728, 189747376], [5, 1618, 548684, 196163656], [0, 0, 4, 4, 2, 1, 2, 2])]
    (by decide +kernel) ⟨t319, trivial⟩

theorem t325 : nodeE 8 [3, 1068, 387000, 142742304] [2, 734, 287428, 118734776] [1, 3, 3, 2, 3, 1, 2, 2] = true :=
  nodeE_split 8 (by decide) [([3, 1068, 387000, 142742304], [3, 974, 345028, 132558776], [1, 1, 3, 3, 2, 3, 1, 2, 2])]
    (by decide +kernel) ⟨t324, trivial⟩

theorem t330 : nodeE 7 [3, 1104, 410328, 154091376] [2, 768, 307080, 127263744] [1, 4, 2, 3, 1, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1104, 410328, 154091376], [3, 1040, 381064, 147387392], [1, 1, 4, 2, 3, 1, 2, 2])]
    (by decide +kernel) ⟨t329, trivial⟩

theorem t332 : nodeE 7 [3, 1104, 410328, 154091376] [1, 462, 213444, 98611128] [2, 4, 2, 3, 1, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1104, 410328, 154091376], [3, 1006, 361412, 138858424], [0, 2, 4, 2, 3, 1, 2, 2])]
    (by decide +kernel) ⟨t331, trivial⟩

theorem t336 : nodeE 7 [3, 1106, 414436, 157612616] [2, 804, 330408, 138612816] [3, 1, 3, 3, 1, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1106, 414436, 157612616], [2, 804, 330408, 138612816], [2, 3, 1, 3, 3, 1, 2, 2])]
    (by decide +kernel) ⟨t335, trivial⟩

theorem t340 : nodeE 8 [2, 800, 320800, 128960000] [2, 768, 307080, 127263744] [2, 1, 2, 3, 3, 1, 2, 2] = true :=
  nodeE_split 8 (by decide) [([2, 800, 320800, 128960000], [2, 768, 307080, 127263744], [2, 2, 1, 2, 3, 3, 1, 2, 2])]
    (by decide +kernel) ⟨t339, trivial⟩

theorem t343 : nodeE 10 [2, 800, 320800, 128960000] [3, 974, 345028, 132558776] [2, 1, 1, 2, 2, 3, 3, 1, 2, 2] = true :=
  nodeE_split 10 (by decide) [([2, 800, 320800, 128960000], [3, 974, 345028, 132558776], [2, 2, 1, 1, 2, 2, 3, 3, 1, 2, 2])]
    (by decide +kernel) ⟨t342, trivial⟩

theorem t349 : nodeE 7 [3, 1142, 437764, 168961688] [3, 1074, 400716, 155916360] [0, 3, 3, 3, 1, 2, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1142, 437764, 168961688], [4, 1346, 474700, 176040008], [1, 0, 3, 3, 3, 1, 2, 2])]
    (by decide +kernel) ⟨t348, trivial⟩

end SevenDeck.Order7.Run
