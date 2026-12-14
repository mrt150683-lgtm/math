import Order7Split
import Order7Run.M0048

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1192 : nodeE 8 [4, 1700, 756184, 350332352] [4, 1704, 762456, 353320080] [1, 3, 2, 3, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1195 : nodeE 8 [6, 2280, 927480, 401928720] [5, 2044, 875744, 390501664] [4, 0, 3, 3, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1197 : nodeE 8 [4, 1736, 779512, 361681424] [4, 1738, 782108, 361849048] [2, 1, 3, 3, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1201 : nodeE 8 [6, 2352, 974568, 425328000] [5, 2116, 922400, 413199808] [3, 3, 0, 4, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1202 : nodeE 8 [5, 2080, 900584, 405204352] [5, 2116, 922400, 413199808] [2, 3, 0, 4, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1204 : nodeE 8 [6, 2386, 994220, 433856968] [6, 2388, 996384, 433323456] [1, 4, 0, 4, 1, 3, 0, 3] = true :=
  by decide +kernel

theorem t1207 : nodeE 8 [5, 2046, 880932, 396675384] [5, 2080, 899072, 401850736] [3, 1, 1, 4, 1, 3, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
