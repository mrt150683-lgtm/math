import Order7Split
import Order7Run.M0045
import Order7Run.M0046
import Order7Run.M0117

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1053 : nodeE 7 [5, 2152, 946304, 426116608] [4, 1816, 842480, 397721248] [2, 1, 4, 4, 1, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2152, 946304, 426116608], [5, 2088, 916464, 417844896], [1, 2, 1, 4, 4, 1, 0, 3])]
    (by decide +kernel) ⟨t1052, trivial⟩

theorem t1056 : nodeE 7 [5, 2152, 946304, 426116608] [5, 2086, 912788, 415024792] [0, 2, 4, 4, 1, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 2152, 946304, 426116608], [6, 2358, 986772, 435148440], [1, 0, 2, 4, 4, 1, 0, 3])]
    (by decide +kernel) ⟨t1055, trivial⟩

theorem t1062 : nodeE 6 [3, 1274, 566068, 263070296] [2, 1012, 512072, 259108432] [3, 3, 2, 2, 0, 3] = true :=
  nodeE_split 6 (by decide) [([5, 1886, 753340, 320375528], [2, 1012, 512072, 259108432], [4, 3, 3, 2, 2, 0, 3])]
    (by decide +kernel) ⟨t1061, trivial⟩

theorem t1064 : nodeE 7 [4, 1616, 683032, 303071984] [2, 1012, 512072, 259108432] [2, 4, 3, 2, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1616, 683032, 303071984], [3, 1284, 586056, 279232080], [1, 2, 4, 3, 2, 2, 0, 3])]
    (by decide +kernel) ⟨t1063, trivial⟩

theorem t1069 : nodeE 7 [5, 1924, 780776, 335245840] [3, 1354, 629036, 299110120] [4, 1, 4, 2, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([5, 1924, 780776, 335245840], [4, 1626, 703020, 319233768], [1, 4, 1, 4, 2, 2, 0, 3])]
    (by decide +kernel) ⟨t1068, trivial⟩

theorem t1072 : nodeE 8 [3, 1312, 593504, 277940608] [2, 1012, 512072, 259108432] [2, 2, 2, 4, 2, 2, 0, 3] = true :=
  nodeE_split 8 (by decide) [([3, 1312, 593504, 277940608], [3, 1252, 569672, 272932432], [1, 2, 2, 2, 4, 2, 2, 0, 3])]
    (by decide +kernel) ⟨t1071, trivial⟩

theorem t1075 : nodeE 7 [4, 1618, 687140, 306593224] [2, 1012, 512072, 259108432] [3, 2, 4, 2, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1618, 687140, 306593224], [4, 1556, 660040, 299355728], [0, 3, 2, 4, 2, 2, 0, 3])]
    (by decide +kernel) ⟨t1074, trivial⟩

theorem t1078 : nodeE 7 [4, 1654, 710468, 317942296] [4, 1624, 699344, 316413664] [0, 3, 4, 2, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1654, 710468, 317942296], [4, 1624, 699344, 316413664], [2, 0, 3, 4, 2, 2, 0, 3])]
    (by decide +kernel) ⟨t1077, trivial⟩

theorem t1080 : nodeE 7 [4, 1654, 710468, 317942296] [3, 1318, 605708, 287761048] [1, 3, 4, 2, 2, 0, 3] = true :=
  nodeE_split 7 (by decide) [([4, 1654, 710468, 317942296], [4, 1590, 679692, 307884696], [1, 1, 3, 4, 2, 2, 0, 3])]
    (by decide +kernel) ⟨t1079, trivial⟩

end SevenDeck.Order7.Run
