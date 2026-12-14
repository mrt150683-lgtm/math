import Order7Split
import Order7Run.M0085
import Order7Run.M0086
import Order7Run.M0087
import Order7Run.M0146

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1987 : nodeE 4 [3, 1524, 785808, 410481216] [3, 1474, 725516, 357719560] [3, 1, 0, 4] = true :=
  nodeE_split 4 (by decide) [([3, 1524, 785808, 410481216], [5, 2234, 1014316, 467463560], [0, 3, 1, 0, 4])]
    (by decide +kernel) ⟨t1986, trivial⟩

theorem t1990 : nodeE 6 [3, 1446, 726372, 376394904] [5, 2232, 1009272, 462156432] [3, 1, 0, 2, 0, 4] = true :=
  nodeE_split 6 (by decide) [([5, 2058, 913644, 433700136], [5, 2232, 1009272, 462156432], [4, 3, 1, 0, 2, 0, 4])]
    (by decide +kernel) ⟨t1989, trivial⟩

theorem t1992 : nodeE 6 [4, 1788, 843336, 416396592] [5, 2232, 1009272, 462156432] [4, 1, 0, 2, 0, 4] = true :=
  nodeE_split 6 (by decide) [([4, 1788, 843336, 416396592], [5, 2232, 1009272, 462156432], [2, 4, 1, 0, 2, 0, 4])]
    (by decide +kernel) ⟨t1991, trivial⟩

theorem t1996 : nodeE 5 [2, 1104, 609408, 336393216] [4, 1852, 864872, 407284432] [2, 0, 2, 0, 4] = true :=
  nodeE_split 5 (by decide) [([2, 1104, 609408, 336393216], [5, 2194, 981836, 447286120], [1, 2, 0, 2, 0, 4]), ([2, 1104, 609408, 336393216], [4, 1852, 864872, 407284432], [2, 2, 0, 2, 0, 4])]
    (by decide +kernel) ⟨t1994, t1995, trivial⟩

theorem t2000 : nodeE 5 [2, 1104, 609408, 336393216] [5, 2192, 977272, 442940432] [0, 1, 2, 0, 4] = true :=
  nodeE_split 5 (by decide) [([3, 1446, 726372, 376394904], [5, 2192, 977272, 442940432], [3, 0, 1, 2, 0, 4])]
    (by decide +kernel) ⟨t1999, trivial⟩

theorem t2005 : nodeE 7 [5, 2094, 936972, 445049208] [5, 2270, 1035724, 474952472] [3, 4, 2, 0, 0, 1, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2366, 1010956, 465172856], [5, 2270, 1035724, 474952472], [3, 3, 4, 2, 0, 0, 1, 4])]
    (by decide +kernel) ⟨t2004, trivial⟩

theorem t2009 : nodeE 6 [3, 1484, 753808, 391265216] [5, 2270, 1035724, 474952472] [2, 3, 0, 0, 1, 4] = true :=
  nodeE_split 6 (by decide) [([5, 2096, 941080, 448570448], [5, 2270, 1035724, 474952472], [4, 2, 3, 0, 0, 1, 4])]
    (by decide +kernel) ⟨t2008, trivial⟩

theorem t2013 : nodeE 5 [4, 1864, 898208, 446137216] [5, 2270, 1035724, 474952472] [4, 0, 0, 1, 4] = true :=
  nodeE_split 5 (by decide) [([4, 1864, 898208, 446137216], [6, 2612, 1152688, 514954160], [1, 4, 0, 0, 1, 4])]
    (by decide +kernel) ⟨t2012, trivial⟩

theorem t2016 : nodeE 5 [2, 1104, 609408, 336393216] [5, 2230, 1003724, 455736472] [1, 1, 0, 1, 4] = true :=
  nodeE_split 5 (by decide) [([3, 1446, 726372, 376394904], [5, 2230, 1003724, 455736472], [3, 1, 1, 0, 1, 4])]
    (by decide +kernel) ⟨t2015, trivial⟩

end SevenDeck.Order7.Run
