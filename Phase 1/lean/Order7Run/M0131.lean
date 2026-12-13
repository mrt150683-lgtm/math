import Order7Split
import Order7Run.M0059
import Order7Run.M0060
import Order7Run.M0128

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1377 : nodeE 7 [5, 2074, 886868, 392030296] [5, 2042, 870196, 384081704] [0, 3, 4, 3, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2074, 886868, 392030296], [6, 2314, 944180, 404205352], [1, 0, 3, 4, 3, 0, 1, 3])]
    (by decide +kernel) ⟨t1376, trivial⟩

theorem t1382 : nodeE 7 [6, 2346, 961740, 413679528] [4, 1810, 827324, 381648472] [4, 3, 1, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2346, 961740, 413679528], [5, 2082, 901308, 401772120], [1, 4, 3, 1, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1381, trivial⟩

theorem t1386 : nodeE 7 [5, 2076, 891432, 396375984] [4, 1810, 827324, 381648472] [2, 4, 1, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2076, 891432, 396375984], [4, 1810, 827324, 381648472], [2, 2, 4, 1, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1385, trivial⟩

theorem t1391 : nodeE 7 [5, 2004, 844776, 373677840] [4, 1772, 799888, 366778160] [4, 1, 2, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2276, 918760, 393801488], [4, 1772, 799888, 366778160], [3, 4, 1, 2, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1390, trivial⟩

theorem t1394 : nodeE 7 [3, 1392, 657504, 316372608] [3, 1430, 682924, 326776472] [2, 2, 2, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1664, 731488, 336496256], [3, 1430, 682924, 326776472], [3, 2, 2, 2, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1393, trivial⟩

theorem t1396 : nodeE 8 [4, 1698, 751140, 345025224] [4, 1702, 756908, 346900120] [1, 3, 2, 2, 4, 0, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1698, 751140, 345025224], [4, 1702, 756908, 346900120], [2, 1, 3, 2, 2, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1395, trivial⟩

theorem t1398 : nodeE 8 [4, 1698, 751140, 345025224] [3, 1430, 682924, 326776472] [2, 3, 2, 2, 4, 0, 1, 3] = true :=
  nodeE_split 8 (by decide) [([4, 1698, 751140, 345025224], [5, 1910, 798124, 354424472], [0, 2, 3, 2, 2, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1397, trivial⟩

theorem t1402 : nodeE 7 [4, 1734, 774468, 356374296] [5, 2042, 870196, 384081704] [0, 3, 2, 4, 0, 1, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2278, 922436, 396621592], [5, 2042, 870196, 384081704], [4, 0, 3, 2, 4, 0, 1, 3])]
    (by decide +kernel) ⟨t1401, trivial⟩

end SevenDeck.Order7.Run
