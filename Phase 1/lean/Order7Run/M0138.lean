import Order7Split
import Order7Run.M0069
import Order7Run.M0070
import Order7Run.M0135

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1600 : nodeE 7 [4, 1580, 659704, 291722912] [3, 1346, 608836, 277730216] [3, 3, 3, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1580, 659704, 291722912], [4, 1618, 682820, 297853864], [1, 3, 3, 3, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1599, trivial⟩

theorem t1603 : nodeE 7 [4, 1616, 683032, 303071984] [5, 1958, 796108, 335035448] [0, 4, 3, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2160, 831000, 343319280], [5, 1958, 796108, 335035448], [4, 0, 4, 3, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1602, trivial⟩

theorem t1605 : nodeE 7 [4, 1616, 683032, 303071984] [4, 1652, 702472, 306382832] [1, 4, 3, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1616, 683032, 303071984], [4, 1652, 702472, 306382832], [2, 1, 4, 3, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1604, trivial⟩

theorem t1609 : nodeE 7 [5, 1924, 780776, 335245840] [5, 2030, 842764, 357733592] [4, 0, 4, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([7, 2468, 928744, 375493136], [5, 2030, 842764, 357733592], [4, 4, 0, 4, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1608, trivial⟩

theorem t1612 : nodeE 7 [3, 1312, 593504, 277940608] [4, 1688, 725800, 317731904] [2, 1, 4, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1856, 741472, 318187904], [4, 1688, 725800, 317731904], [4, 2, 1, 4, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1611, trivial⟩

theorem t1614 : nodeE 7 [4, 1618, 687140, 306593224] [4, 1688, 725800, 317731904] [3, 1, 4, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1618, 687140, 306593224], [4, 1688, 725800, 317731904], [2, 3, 1, 4, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1613, trivial⟩

theorem t1616 : nodeE 7 [5, 1924, 780776, 335245840] [4, 1688, 725800, 317731904] [4, 1, 4, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1924, 780776, 335245840], [6, 2232, 873768, 357979200], [0, 4, 1, 4, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1615, trivial⟩

theorem t1619 : nodeE 7 [3, 1312, 593504, 277940608] [4, 1652, 702472, 306382832] [1, 2, 4, 0, 2, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1584, 667488, 298064256], [4, 1652, 702472, 306382832], [3, 1, 2, 4, 0, 2, 1, 3])]
    (by decide +kernel) ⟨t1618, trivial⟩

theorem t1625 : nodeE 8 [4, 1472, 589288, 256974560] [3, 1306, 576836, 258514216] [3, 3, 3, 1, 1, 2, 1, 3] = true :=
  nodeE_split 8 (by decide) [([5, 1712, 646888, 270798560], [3, 1306, 576836, 258514216], [3, 3, 3, 3, 1, 1, 2, 1, 3])]
    (by decide +kernel) ⟨t1624, trivial⟩

end SevenDeck.Order7.Run
