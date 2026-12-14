import Order7Split
import Order7Run.M0053
import Order7Run.M0054
import Order7Run.M0055
import Order7Run.M0124

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1252 : nodeE 7 [2, 1014, 518148, 266807736] [3, 1318, 605708, 287761048] [1, 2, 2, 2, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([2, 1014, 518148, 266807736], [3, 1318, 605708, 287761048], [2, 1, 2, 2, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1251, trivial⟩

theorem t1258 : nodeE 6 [3, 1394, 662548, 321679736] [4, 1696, 746000, 339111808] [0, 3, 2, 3, 0, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1394, 662548, 321679736], [4, 1696, 746000, 339111808], [2, 0, 3, 2, 3, 0, 3]), ([3, 1394, 662548, 321679736], [5, 2002, 839636, 367764424], [1, 0, 3, 2, 3, 0, 3])]
    (by decide +kernel) ⟨t1256, t1257, trivial⟩

theorem t1262 : nodeE 7 [5, 2046, 881820, 398200968] [5, 2114, 917836, 408854120] [4, 1, 0, 3, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([6, 2318, 955804, 418324616], [5, 2114, 917836, 408854120], [3, 4, 1, 0, 3, 3, 0, 3])]
    (by decide +kernel) ⟨t1261, trivial⟩

theorem t1265 : nodeE 7 [3, 1434, 694548, 340895736] [4, 1772, 800872, 368852432] [2, 2, 0, 3, 3, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1706, 768532, 361019384], [4, 1772, 800872, 368852432], [3, 2, 2, 0, 3, 3, 0, 3])]
    (by decide +kernel) ⟨t1264, trivial⟩

theorem t1269 : nodeE 6 [4, 1776, 811512, 380897424] [4, 1772, 800872, 368852432] [3, 0, 3, 3, 0, 3] = true :=
  nodeE_split 6 (by decide) [([4, 1776, 811512, 380897424], [6, 2384, 988144, 426157664], [0, 3, 0, 3, 3, 0, 3])]
    (by decide +kernel) ⟨t1268, trivial⟩

theorem t1273 : nodeE 6 [3, 1434, 694548, 340895736] [5, 2076, 890400, 393983808] [0, 1, 3, 3, 0, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1434, 694548, 340895736], [5, 2076, 890400, 393983808], [2, 0, 1, 3, 3, 0, 3]), ([4, 1740, 788184, 369548352], [5, 2076, 890400, 393983808], [3, 0, 1, 3, 3, 0, 3])]
    (by decide +kernel) ⟨t1271, t1272, trivial⟩

theorem t1275 : nodeE 6 [3, 1434, 694548, 340895736] [4, 1734, 773436, 353982120] [1, 1, 3, 3, 0, 3] = true :=
  nodeE_split 6 (by decide) [([3, 1434, 694548, 340895736], [5, 2040, 867072, 382634736], [1, 1, 1, 3, 3, 0, 3])]
    (by decide +kernel) ⟨t1274, trivial⟩

theorem t1280 : nodeE 7 [6, 2430, 1035828, 462725784] [5, 2232, 1009272, 462156432] [4, 3, 1, 0, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([7, 2702, 1109812, 482849432], [5, 2232, 1009272, 462156432], [3, 4, 3, 1, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1279, trivial⟩

theorem t1283 : nodeE 7 [5, 2160, 965520, 445422240] [5, 2232, 1009272, 462156432] [2, 4, 1, 0, 4, 0, 3] = true :=
  nodeE_split 7 (by decide) [([7, 2704, 1113488, 485669536], [5, 2232, 1009272, 462156432], [4, 2, 4, 1, 0, 4, 0, 3])]
    (by decide +kernel) ⟨t1282, trivial⟩

end SevenDeck.Order7.Run
