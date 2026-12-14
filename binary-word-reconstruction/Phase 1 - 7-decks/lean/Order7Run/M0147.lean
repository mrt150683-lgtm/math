import Order7Split
import Order7Run.M0083
import Order7Run.M0084
import Order7Run.M0144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1930 : nodeE 7 [6, 2474, 1081372, 499921208] [5, 2314, 1078316, 505895560] [3, 4, 3, 0, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([7, 2746, 1155356, 520044856], [5, 2314, 1078316, 505895560], [3, 3, 4, 3, 0, 1, 0, 4])]
    (by decide +kernel) ⟨t1929, trivial⟩

theorem t1932 : nodeE 7 [7, 2780, 1175008, 528573824] [5, 2314, 1078316, 505895560] [4, 4, 3, 0, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([7, 2780, 1175008, 528573824], [6, 2586, 1152300, 526019208], [1, 4, 4, 3, 0, 1, 0, 4])]
    (by decide +kernel) ⟨t1931, trivial⟩

theorem t1936 : nodeE 7 [6, 2476, 1085480, 503442448] [5, 2314, 1078316, 505895560] [4, 2, 4, 0, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2476, 1085480, 503442448], [5, 2314, 1078316, 505895560], [2, 4, 2, 4, 0, 1, 0, 4])]
    (by decide +kernel) ⟨t1935, trivial⟩

theorem t1939 : nodeE 7 [5, 2206, 1015172, 486138904] [5, 2314, 1078316, 505895560] [2, 3, 4, 0, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2478, 1089156, 506262552], [5, 2314, 1078316, 505895560], [3, 2, 3, 4, 0, 1, 0, 4])]
    (by decide +kernel) ⟨t1938, trivial⟩

theorem t1941 : nodeE 7 [6, 2512, 1108808, 514791520] [5, 2314, 1078316, 505895560] [3, 3, 4, 0, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2512, 1108808, 514791520], [6, 2586, 1152300, 526019208], [1, 3, 3, 4, 0, 1, 0, 4])]
    (by decide +kernel) ⟨t1940, trivial⟩

theorem t1944 : nodeE 7 [6, 2548, 1132136, 526140592] [7, 2926, 1265588, 563200792] [0, 4, 4, 0, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([7, 2820, 1206120, 546264240], [7, 2926, 1265588, 563200792], [3, 0, 4, 4, 0, 1, 0, 4])]
    (by decide +kernel) ⟨t1943, trivial⟩

theorem t1950 : nodeE 7 [4, 1752, 820008, 405047520] [4, 1894, 901916, 431807560] [3, 3, 2, 1, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([6, 2296, 967976, 445294816], [4, 1894, 901916, 431807560], [4, 3, 3, 2, 1, 1, 0, 4])]
    (by decide +kernel) ⟨t1949, trivial⟩

theorem t1952 : nodeE 7 [5, 2058, 913644, 433700136] [4, 1894, 901916, 431807560] [4, 3, 2, 1, 1, 0, 4] = true :=
  nodeE_split 7 (by decide) [([5, 2058, 913644, 433700136], [5, 2166, 975900, 451931208], [1, 4, 3, 2, 1, 1, 0, 4])]
    (by decide +kernel) ⟨t1951, trivial⟩

end SevenDeck.Order7.Run
