import Order7Split
import Order7Run.M0018

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t490 : nodeE 10 [2, 480, 115200, 27648000] [2, 482, 118084, 29384648] [1, 4, 1, 2, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t493 : nodeE 12 [2, 420, 88200, 18522000] [2, 396, 81936, 17620416] [1, 2, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t497 : nodeE 11 [2, 364, 66248, 12057136] [1, 210, 44100, 9261000] [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t499 : nodeD [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 4 [94, 51888, 28642176] [172, 79980, 37508040] [(true, false, false, true), (false, false, false, false), (true, false, false, true), (false, true, true, false)] = true :=
  by decide +kernel

theorem t501 : nodeD [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 4 [176, 86328, 43106976] [176, 85272, 41399424] [(false, true, true, false), (true, false, false, true), (true, false, false, true), (false, true, true, false)] = true :=
  by decide +kernel

theorem t521 : nodeE 11 [1, 210, 44100, 9261000] [2, 364, 66248, 12057136] [0, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

theorem t524 : nodeE 12 [2, 396, 81936, 17620416] [2, 420, 88200, 18522000] [3, 2, 0, 3, 2, 2, 2, 2, 2, 2, 2, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
