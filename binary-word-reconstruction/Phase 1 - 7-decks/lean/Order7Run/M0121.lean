import Order7Split
import Order7Run.M0046
import Order7Run.M0047
import Order7Run.M0118

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1085 : nodeE 7 [5, 1962, 808668, 350940600] [3, 1392, 656472, 313980432] [3, 4, 1, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1962, 808668, 350940600], [4, 1664, 730456, 334104080], [1, 3, 4, 1, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1084, trivial⟩

theorem t1090 : nodeE 8 [4, 1550, 648724, 291060872] [2, 1012, 512072, 259108432] [3, 3, 2, 2, 3, 2, 0, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1550, 648724, 291060872], [4, 1492, 627272, 286756432], [0, 3, 3, 2, 2, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1089, trivial⟩

theorem t1093 : nodeE 7 [4, 1584, 668376, 299589840] [2, 1012, 512072, 259108432] [4, 2, 2, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1584, 668376, 299589840], [3, 1284, 586056, 279232080], [1, 4, 2, 2, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1092, trivial⟩

theorem t1096 : nodeE 7 [3, 1314, 598068, 282286296] [3, 1318, 605708, 287761048] [1, 3, 2, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1586, 672052, 302409944], [3, 1318, 605708, 287761048], [3, 1, 3, 2, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1095, trivial⟩

theorem t1098 : nodeE 8 [3, 1314, 598068, 282286296] [3, 1284, 586056, 279232080] [1, 2, 3, 2, 3, 2, 0, 3] = true :=
  nodeE_split 8 (by decide) [([3, 1314, 598068, 282286296], [3, 1284, 586056, 279232080], [2, 1, 2, 3, 2, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1097, trivial⟩

theorem t1100 : nodeE 9 [3, 1314, 598068, 282286296] [4, 1492, 627272, 286756432] [0, 2, 2, 3, 2, 3, 2, 0, 3] = true :=
  nodeE_split 9 (by decide) [([3, 1314, 598068, 282286296], [4, 1492, 627272, 286756432], [2, 0, 2, 2, 3, 2, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1099, trivial⟩

theorem t1105 : nodeE 7 [4, 1656, 715032, 322287984] [4, 1624, 699344, 316413664] [0, 4, 2, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1656, 715032, 322287984], [5, 1896, 773328, 336537312], [1, 0, 4, 2, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1104, trivial⟩

theorem t1109 : nodeE 7 [4, 1658, 719140, 325809224] [4, 1696, 746000, 339111808] [3, 0, 3, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2202, 867108, 366056520], [4, 1696, 746000, 339111808], [4, 3, 0, 3, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1108, trivial⟩

theorem t1111 : nodeE 7 [5, 1964, 812776, 354461840] [4, 1696, 746000, 339111808] [4, 0, 3, 3, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1964, 812776, 354461840], [4, 1696, 746000, 339111808], [2, 4, 0, 3, 3, 2, 0, 3])]
    (by decide +kernel) ⟨t1110, trivial⟩

end SevenDeck.Order7.Run
