import Order7Split
import Order7Run.M0084
import Order7Run.M0085
import Order7Run.M0145

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1955 : nodeE 7 [4, 1788, 843336, 416396592] [4, 1894, 901916, 431807560] [2, 4, 2, 1, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([5, 2060, 917320, 436520240], [4, 1894, 901916, 431807560], [3, 2, 4, 2, 1, 1, 0, 4])]
    (by decide +kernel) ⟨t1954, trivial⟩

theorem t1960 : nodeE 7 [5, 2096, 941080, 448570448] [5, 2236, 1018880, 471809248] [4, 1, 3, 1, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2368, 1015064, 468694096], [5, 2236, 1018880, 471809248], [3, 4, 1, 3, 1, 1, 0, 4])]
    (by decide +kernel) ⟨t1959, trivial⟩

theorem t1963 : nodeE 7 [3, 1484, 753808, 391265216] [4, 1894, 901916, 431807560] [2, 2, 3, 1, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([4, 1756, 827792, 411388864], [4, 1894, 901916, 431807560], [3, 2, 2, 3, 1, 1, 0, 4])]
    (by decide +kernel) ⟨t1962, trivial⟩

theorem t1967 : nodeE 6 [4, 1826, 870772, 431266904] [4, 1894, 901916, 431807560] [3, 3, 1, 1, 0, 4] = true :=
  nodeE_split 6 (by decide) [([4, 1826, 870772, 431266904], [6, 2506, 1089188, 489112792], [0, 3, 3, 1, 1, 0, 4])]
    (by decide +kernel) ⟨t1966, trivial⟩

theorem t1970 : nodeE 6 [4, 1864, 898208, 446137216] [6, 2578, 1135844, 511810936] [0, 4, 1, 1, 0, 4] = true :=
  nodeE_split 6 (by decide) [([5, 2170, 991844, 474789832], [6, 2578, 1135844, 511810936], [3, 0, 4, 1, 1, 0, 4])]
    (by decide +kernel) ⟨t1969, trivial⟩

theorem t1974 : nodeE 7 [5, 2094, 936972, 445049208] [5, 2234, 1014316, 467463560] [3, 4, 0, 2, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2366, 1010956, 465172856], [5, 2234, 1014316, 467463560], [3, 3, 4, 0, 2, 1, 0, 4])]
    (by decide +kernel) ⟨t1973, trivial⟩

theorem t1979 : nodeE 6 [2, 1104, 609408, 336393216] [4, 1854, 869916, 412591560] [2, 1, 2, 1, 0, 4] = true :=
  nodeE_split 6 (by decide) [([3, 1410, 703044, 365045832], [4, 1854, 869916, 412591560], [3, 2, 1, 2, 1, 0, 4])]
    (by decide +kernel) ⟨t1978, trivial⟩

theorem t1981 : nodeE 6 [3, 1446, 726372, 376394904] [4, 1854, 869916, 412591560] [3, 1, 2, 1, 0, 4] = true :=
  nodeE_split 6 (by decide) [([3, 1446, 726372, 376394904], [4, 1854, 869916, 412591560], [2, 3, 1, 2, 1, 0, 4])]
    (by decide +kernel) ⟨t1980, trivial⟩

theorem t1984 : nodeE 5 [2, 1104, 609408, 336393216] [3, 1474, 725516, 357719560] [2, 2, 1, 0, 4] = true :=
  nodeE_split 5 (by decide) [([2, 1104, 609408, 336393216], [5, 2158, 959444, 437722936], [0, 2, 2, 1, 0, 4])]
    (by decide +kernel) ⟨t1983, trivial⟩

end SevenDeck.Order7.Run
