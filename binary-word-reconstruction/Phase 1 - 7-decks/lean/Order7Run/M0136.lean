import Order7Split
import Order7Run.M0066
import Order7Run.M0067
import Order7Run.M0133

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1536 : nodeE 7 [4, 1584, 668376, 299589840] [4, 1690, 730844, 323039032] [4, 1, 1, 3, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2128, 816344, 339837136], [4, 1690, 730844, 323039032], [4, 4, 1, 1, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1535, trivial⟩

theorem t1539 : nodeE 8 [4, 1516, 629072, 282531904] [3, 1348, 613880, 283037344] [4, 2, 2, 1, 3, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1516, 629072, 282531904], [3, 1348, 613880, 283037344], [2, 4, 2, 2, 1, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1538, trivial⟩

theorem t1542 : nodeE 9 [4, 1518, 632340, 284761224] [3, 1348, 613880, 283037344] [3, 2, 3, 2, 1, 3, 1, 1, 3] = true :=
  nodeE_split 9 (by decide) [([4, 1518, 632340, 284761224], [3, 1348, 613880, 283037344], [2, 3, 2, 3, 2, 1, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1541, trivial⟩

theorem t1545 : nodeE 9 [4, 1550, 648724, 291060872] [3, 1348, 613880, 283037344] [2, 3, 3, 2, 1, 3, 1, 1, 3] = true :=
  nodeE_split 9 (by decide) [([4, 1550, 648724, 291060872], [4, 1558, 657980, 292298344], [1, 2, 3, 3, 2, 1, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1544, trivial⟩

theorem t1549 : nodeE 7 [4, 1584, 668376, 299589840] [3, 1348, 613880, 283037344] [4, 2, 1, 3, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1584, 668376, 299589840], [4, 1620, 687864, 303160992], [1, 4, 2, 1, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1548, trivial⟩

theorem t1552 : nodeE 7 [3, 1314, 598068, 282286296] [4, 1654, 707516, 311689960] [1, 3, 1, 3, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1314, 598068, 282286296], [4, 1654, 707516, 311689960], [2, 1, 3, 1, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1551, trivial⟩

theorem t1554 : nodeE 7 [3, 1314, 598068, 282286296] [3, 1348, 613880, 283037344] [2, 3, 1, 3, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([3, 1314, 598068, 282286296], [4, 1620, 687864, 303160992], [1, 2, 3, 1, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1553, trivial⟩

theorem t1558 : nodeE 8 [5, 1822, 722708, 311184520] [4, 1652, 703408, 308168720] [4, 3, 0, 2, 3, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([5, 1822, 722708, 311184520], [4, 1652, 703408, 308168720], [2, 4, 3, 0, 2, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1557, trivial⟩

theorem t1561 : nodeE 7 [4, 1584, 668376, 299589840] [4, 1652, 703408, 308168720] [4, 0, 2, 3, 1, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1584, 668376, 299589840], [4, 1652, 703408, 308168720], [2, 4, 0, 2, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1560, trivial⟩

theorem t1564 : nodeE 8 [2, 972, 481104, 242284608] [3, 1310, 586444, 268167032] [2, 2, 1, 2, 3, 1, 1, 3] = true :=
  nodeE_split 8 (by decide) [([3, 1212, 538704, 256108608], [3, 1310, 586444, 268167032], [3, 2, 2, 1, 2, 3, 1, 1, 3])]
    (by decide +kernel) ⟨t1563, trivial⟩

end SevenDeck.Order7.Run
