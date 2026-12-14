import Order7Split
import Order7Run.M0043
import Order7Run.M0044
import Order7Run.M0045
import Order7Run.M0116

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1021 : nodeE 5 [2, 1012, 512072, 259108432] [4, 1684, 715688, 306966256] [0, 2, 0, 4, 2] = true :=
  nodeE_split 5 (by decide) [([2, 1012, 512072, 259108432], [5, 2026, 832652, 346967944], [1, 0, 2, 0, 4, 2])]
    (by decide +kernel) ⟨t1020, trivial⟩

theorem t1025 : nodeE 5 [2, 1012, 512072, 259108432] [5, 2062, 855044, 356531128] [0, 0, 1, 4, 2] = true :=
  nodeE_split 5 (by decide) [([2, 1012, 512072, 259108432], [5, 2062, 855044, 356531128], [2, 0, 0, 1, 4, 2])]
    (by decide +kernel) ⟨t1024, trivial⟩

theorem t1031 : nodeE 6 [6, 2416, 1003832, 432031984] [3, 1474, 725516, 357719560] [4, 4, 3, 1, 0, 3] = true :=
  nodeE_split 6 (by decide) [([6, 2416, 1003832, 432031984], [4, 1780, 819152, 386372176], [1, 4, 4, 3, 1, 0, 3])]
    (by decide +kernel) ⟨t1030, trivial⟩

theorem t1035 : nodeE 6 [5, 2076, 891432, 396375984] [3, 1474, 725516, 357719560] [4, 2, 4, 1, 0, 3] = true :=
  nodeE_split 6 (by decide) [([5, 2076, 891432, 396375984], [3, 1474, 725516, 357719560], [2, 4, 2, 4, 1, 0, 3])]
    (by decide +kernel) ⟨t1034, trivial⟩

theorem t1038 : nodeE 6 [4, 1772, 801904, 371244608] [3, 1474, 725516, 357719560] [2, 3, 4, 1, 0, 3] = true :=
  nodeE_split 6 (by decide) [([5, 2078, 895540, 399897224], [3, 1474, 725516, 357719560], [3, 2, 3, 4, 1, 0, 3])]
    (by decide +kernel) ⟨t1037, trivial⟩

theorem t1040 : nodeE 7 [5, 2114, 918868, 411246296] [4, 1780, 819152, 386372176] [1, 3, 3, 4, 1, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2114, 918868, 411246296], [4, 1780, 819152, 386372176], [2, 1, 3, 3, 4, 1, 0, 3])]
    (by decide +kernel) ⟨t1039, trivial⟩

theorem t1044 : nodeE 7 [6, 2456, 1035832, 451247984] [5, 2086, 912788, 415024792] [0, 4, 3, 4, 1, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2456, 1035832, 451247984], [7, 2630, 1060756, 455272088], [0, 0, 4, 3, 4, 1, 0, 3])]
    (by decide +kernel) ⟨t1043, trivial⟩

theorem t1049 : nodeE 6 [5, 2152, 946304, 426116608] [5, 2158, 959444, 437722936] [0, 4, 4, 1, 0, 3] = true :=
  nodeE_split 6 (by decide) [([7, 2764, 1133576, 483421840], [5, 2158, 959444, 437722936], [4, 0, 4, 4, 1, 0, 3]), ([6, 2458, 1039940, 454769224], [5, 2158, 959444, 437722936], [3, 0, 4, 4, 1, 0, 3])]
    (by decide +kernel) ⟨t1047, t1048, trivial⟩

theorem t1051 : nodeE 7 [5, 2152, 946304, 426116608] [5, 2122, 936116, 426373864] [1, 1, 4, 4, 1, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2424, 1020288, 446240256], [5, 2122, 936116, 426373864], [3, 1, 1, 4, 4, 1, 0, 3])]
    (by decide +kernel) ⟨t1050, trivial⟩

end SevenDeck.Order7.Run
