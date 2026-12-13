import Order7Split
import Order7Run.M0040

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1002 : nodeE 8 [7, 2510, 964276, 396662648] [5, 2104, 892088, 381054256] [4, 4, 3, 0, 1, 0, 4, 2] = true :=
  by decide +kernel

theorem t1005 : nodeE 8 [5, 2002, 839636, 367764424] [5, 2104, 892088, 381054256] [2, 3, 4, 0, 1, 0, 4, 2] = true :=
  by decide +kernel

theorem t1007 : nodeE 7 [4, 1696, 746000, 339111808] [5, 2104, 892088, 381054256] [2, 4, 0, 1, 0, 4, 2] = true :=
  by decide +kernel

theorem t1010 : nodeE 7 [3, 1318, 605708, 287761048] [4, 1724, 747688, 326182256] [3, 2, 1, 1, 0, 4, 2] = true :=
  by decide +kernel

theorem t1012 : nodeE 7 [3, 1354, 629036, 299110120] [5, 2030, 841324, 354834872] [1, 3, 1, 1, 0, 4, 2] = true :=
  by decide +kernel

theorem t1015 : nodeE 7 [4, 1624, 699344, 316413664] [5, 2028, 837216, 351313632] [4, 0, 2, 1, 0, 4, 2] = true :=
  by decide +kernel

theorem t1017 : nodeE 6 [2, 1012, 512072, 259108432] [4, 1686, 720252, 311311944] [1, 2, 1, 0, 4, 2] = true :=
  by decide +kernel

theorem t1020 : nodeE 6 [2, 1012, 512072, 259108432] [5, 2026, 832652, 346967944] [1, 0, 2, 0, 4, 2] = true :=
  by decide +kernel

theorem t1024 : nodeE 6 [2, 1012, 512072, 259108432] [5, 2062, 855044, 356531128] [2, 0, 0, 1, 4, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
