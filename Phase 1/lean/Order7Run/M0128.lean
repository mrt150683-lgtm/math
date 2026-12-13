import Order7Split
import Order7Run.M0055
import Order7Run.M0056
import Order7Run.M0125

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1285 : nodeE 7 [6, 2466, 1059156, 474074856] [5, 2232, 1009272, 462156432] [3, 4, 1, 0, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2466, 1059156, 474074856], [5, 2232, 1009272, 462156432], [2, 3, 4, 1, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1284, trivial⟩

theorem t1289 : nodeE 7 [4, 1782, 825228, 394071480] [4, 1852, 864872, 407284432] [3, 2, 2, 0, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2054, 899212, 414195128], [4, 1852, 864872, 407284432], [3, 3, 2, 2, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1288, trivial⟩

theorem t1291 : nodeE 7 [5, 2088, 918864, 422724096] [4, 1852, 864872, 407284432] [4, 2, 2, 0, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2088, 918864, 422724096], [5, 2124, 938856, 427408080], [1, 4, 2, 2, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1290, trivial⟩

theorem t1294 : nodeE 7 [4, 1818, 848556, 405420552] [5, 2158, 958508, 435937048] [1, 3, 2, 0, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2362, 996524, 445667848], [5, 2158, 958508, 435937048], [4, 1, 3, 2, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1293, trivial⟩

theorem t1296 : nodeE 7 [4, 1818, 848556, 405420552] [4, 1852, 864872, 407284432] [2, 3, 2, 0, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1818, 848556, 405420552], [5, 2124, 938856, 427408080], [1, 2, 3, 2, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1295, trivial⟩

theorem t1299 : nodeE 6 [5, 2160, 965520, 445422240] [4, 1852, 864872, 407284432] [4, 2, 0, 4, 0, 3] = true :=
  nodeE_split 6 (by decide) [([5, 2160, 965520, 445422240], [6, 2464, 1052144, 464589664], [0, 4, 2, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1298, trivial⟩

theorem t1302 : nodeE 7 [6, 2468, 1063264, 477596096] [6, 2536, 1098800, 487287808] [4, 0, 3, 0, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2468, 1063264, 477596096], [6, 2536, 1098800, 487287808], [2, 4, 0, 3, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1301, trivial⟩

theorem t1305 : nodeE 7 [4, 1856, 875992, 420290864] [5, 2194, 981836, 447286120] [2, 1, 3, 0, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2128, 949976, 440414512], [5, 2194, 981836, 447286120], [3, 2, 1, 3, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1304, trivial⟩

theorem t1309 : nodeE 6 [4, 1856, 875992, 420290864] [4, 1852, 864872, 407284432] [2, 3, 0, 4, 0, 3] = true :=
  nodeE_split 6 (by decide) [([4, 1856, 875992, 420290864], [6, 2464, 1052144, 464589664], [0, 2, 3, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1308, trivial⟩

end SevenDeck.Order7.Run
