import Order7Split
import Order7Run.M0020
import Order7Run.M0021
import Order7Run.M0022
import Order7Run.M0100

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t485 : nodeE 9 [2, 512, 131584, 33947648] [1, 306, 93636, 28652616] [3, 3, 1, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([3, 722, 175684, 43208648], [1, 306, 93636, 28652616], [3, 3, 3, 1, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t484, trivial⟩

theorem t489 : nodeE 9 [1, 240, 57600, 13824000] [1, 272, 73984, 20123648] [3, 1, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([2, 450, 101700, 23085000], [1, 272, 73984, 20123648], [3, 3, 1, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t488, trivial⟩

theorem t491 : nodeE 9 [2, 480, 115200, 27648000] [1, 272, 73984, 20123648] [4, 1, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([2, 480, 115200, 27648000], [2, 482, 118084, 29384648], [1, 4, 1, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t490, trivial⟩

theorem t494 : nodeE 11 [2, 420, 88200, 18522000] [1, 240, 57600, 13824000] [2, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 11 (by decide) [([2, 420, 88200, 18522000], [2, 396, 81936, 17620416], [1, 2, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t493, trivial⟩

theorem t498 : nodeE 10 [] [1, 210, 44100, 9261000] [1, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 10 (by decide) [([2, 364, 66248, 12057136], [1, 210, 44100, 9261000], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t497, trivial⟩

theorem t500 : nodeD [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 3 [94, 51888, 28642176] [90, 45540, 23043240] [(false, false, false, false), (true, false, false, true), (false, true, true, false)] = true :=
  nodeD_split [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] rfl 3 (by decide) [([94, 51888, 28642176], [172, 79980, 37508040], [(true, false, false, true), (false, false, false, false), (true, false, false, true), (false, true, true, false)])]
    (by decide +kernel) ⟨t499, trivial⟩

theorem t502 : nodeD [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 3 [94, 51888, 28642176] [176, 85272, 41399424] [(true, false, false, true), (true, false, false, true), (false, true, true, false)] = true :=
  nodeD_split [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] rfl 3 (by decide) [([176, 86328, 43106976], [176, 85272, 41399424], [(false, true, true, false), (true, false, false, true), (true, false, false, true), (false, true, true, false)])]
    (by decide +kernel) ⟨t501, trivial⟩

theorem t522 : nodeE 10 [1, 210, 44100, 9261000] [] [3, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 10 (by decide) [([1, 210, 44100, 9261000], [2, 364, 66248, 12057136], [0, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t521, trivial⟩

theorem t525 : nodeE 11 [1, 240, 57600, 13824000] [2, 420, 88200, 18522000] [2, 0, 3, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 11 (by decide) [([2, 396, 81936, 17620416], [2, 420, 88200, 18522000], [3, 2, 0, 3, 2, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t524, trivial⟩

theorem t530 : nodeE 9 [1, 272, 73984, 20123648] [2, 480, 115200, 27648000] [0, 3, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([2, 482, 118084, 29384648], [2, 480, 115200, 27648000], [3, 0, 3, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t529, trivial⟩

theorem t532 : nodeE 9 [1, 272, 73984, 20123648] [1, 240, 57600, 13824000] [1, 3, 2, 2, 2, 2, 2, 2, 2] = true :=
  nodeE_split 9 (by decide) [([1, 272, 73984, 20123648], [2, 450, 101700, 23085000], [1, 1, 3, 2, 2, 2, 2, 2, 2, 2])]
    (by decide +kernel) ⟨t531, trivial⟩

end SevenDeck.Order7.Run
