import Order7Split
import Order7Run.M0051
import Order7Run.M0052
import Order7Run.M0122

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1196 : nodeE 7 [4, 1736, 779512, 361681424] [5, 2044, 875744, 390501664] [0, 3, 3, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2280, 927480, 401928720], [5, 2044, 875744, 390501664], [4, 0, 3, 3, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1195, trivial⟩

theorem t1198 : nodeE 7 [4, 1736, 779512, 361681424] [4, 1738, 782108, 361849048] [1, 3, 3, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1736, 779512, 361681424], [4, 1738, 782108, 361849048], [2, 1, 3, 3, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1197, trivial⟩

theorem t1203 : nodeE 7 [5, 2080, 900584, 405204352] [5, 2116, 922400, 413199808] [3, 0, 4, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2352, 974568, 425328000], [5, 2116, 922400, 413199808], [3, 3, 0, 4, 1, 3, 0, 3]), ([5, 2080, 900584, 405204352], [5, 2116, 922400, 413199808], [2, 3, 0, 4, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1201, t1202, trivial⟩

theorem t1205 : nodeE 7 [6, 2386, 994220, 433856968] [5, 2116, 922400, 413199808] [4, 0, 4, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2386, 994220, 433856968], [6, 2388, 996384, 433323456], [1, 4, 0, 4, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1204, trivial⟩

theorem t1208 : nodeE 7 [4, 1774, 806948, 376551736] [5, 2080, 899072, 401850736] [1, 1, 4, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2046, 880932, 396675384], [5, 2080, 899072, 401850736], [3, 1, 1, 4, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1207, trivial⟩

theorem t1210 : nodeE 7 [4, 1774, 806948, 376551736] [4, 1774, 805436, 373198120] [2, 1, 4, 1, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1774, 806948, 376551736], [5, 2046, 879420, 393321768], [1, 2, 1, 4, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1209, trivial⟩

theorem t1213 : nodeE 6 [4, 1774, 806948, 376551736] [3, 1432, 688472, 333196432] [2, 4, 1, 3, 0, 3] = true :=
  nodeE_split 6 (by decide) [([4, 1774, 806948, 376551736], [5, 2044, 875744, 390501664], [0, 2, 4, 1, 3, 0, 3])]
    (by decide +kernel) ⟨t1212, trivial⟩

theorem t1217 : nodeE 7 [5, 2004, 845712, 375463728] [4, 1772, 800872, 368852432] [3, 4, 0, 2, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2276, 919696, 395587376], [4, 1772, 800872, 368852432], [3, 3, 4, 0, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1216, trivial⟩

theorem t1219 : nodeE 7 [6, 2310, 939348, 404116344] [4, 1772, 800872, 368852432] [4, 4, 0, 2, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2310, 939348, 404116344], [5, 2044, 874856, 388976080], [1, 4, 4, 0, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1218, trivial⟩

end SevenDeck.Order7.Run
