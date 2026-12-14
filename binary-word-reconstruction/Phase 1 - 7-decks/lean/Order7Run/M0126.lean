import Order7Split
import Order7Run.M0052
import Order7Run.M0053
import Order7Run.M0123

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1223 : nodeE 7 [4, 1626, 705420, 324112968] [3, 1392, 656472, 313980432] [4, 2, 1, 2, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1626, 705420, 324112968], [3, 1392, 656472, 313980432], [2, 4, 2, 1, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1222, trivial⟩

theorem t1227 : nodeE 8 [3, 1356, 635112, 306809424] [3, 1392, 656472, 313980432] [2, 2, 3, 1, 2, 3, 0, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1596, 692712, 320633424], [3, 1392, 656472, 313980432], [3, 2, 2, 3, 1, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1226, trivial⟩

theorem t1231 : nodeE 7 [4, 1662, 728748, 335462040] [3, 1392, 656472, 313980432] [3, 3, 1, 2, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1662, 728748, 335462040], [5, 1936, 804440, 354227728], [0, 3, 3, 1, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1230, trivial⟩

theorem t1234 : nodeE 7 [4, 1698, 752076, 346811112] [5, 2004, 843744, 371285664] [0, 4, 1, 2, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1970, 826060, 366934760], [5, 2004, 843744, 371285664], [3, 0, 4, 1, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1233, trivial⟩

theorem t1236 : nodeE 7 [4, 1698, 752076, 346811112] [4, 1698, 750108, 342633048] [1, 4, 1, 2, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1698, 752076, 346811112], [5, 1970, 824092, 362756696], [1, 1, 4, 1, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1235, trivial⟩

theorem t1240 : nodeE 7 [4, 1626, 705420, 324112968] [4, 1696, 746000, 339111808] [4, 0, 2, 2, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1898, 779404, 344236616], [4, 1696, 746000, 339111808], [3, 4, 0, 2, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1239, trivial⟩

theorem t1243 : nodeE 8 [4, 1558, 666116, 307055032] [3, 1354, 629036, 299110120] [4, 2, 1, 2, 2, 3, 0, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1558, 666116, 307055032], [3, 1354, 629036, 299110120], [2, 4, 2, 1, 2, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1242, trivial⟩

theorem t1247 : nodeE 8 [3, 1320, 611784, 295460352] [3, 1354, 629036, 299110120] [2, 3, 1, 2, 2, 3, 0, 3] = true :=
  nodeE_split 8 (by decide) [([3, 1320, 611784, 295460352], [3, 1354, 629036, 299110120], [2, 2, 3, 1, 2, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1246, trivial⟩

end SevenDeck.Order7.Run
