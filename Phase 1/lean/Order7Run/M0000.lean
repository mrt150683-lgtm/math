import Order7Split

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t0 : nodeE 6 [5, 2062, 855044, 356531128] [2, 1012, 512072, 259108432] [2, 4, 4, 3, 0, 2] = true :=
  by decide +kernel

theorem t4 : nodeE 6 [5, 2026, 832652, 346967944] [2, 1012, 512072, 259108432] [3, 4, 2, 4, 0, 2] = true :=
  by decide +kernel

theorem t7 : nodeE 7 [5, 2028, 837216, 351313632] [4, 1624, 699344, 316413664] [0, 4, 2, 3, 4, 0, 2] = true :=
  by decide +kernel

theorem t9 : nodeE 6 [4, 1686, 720252, 311311944] [2, 1012, 512072, 259108432] [3, 2, 3, 4, 0, 2] = true :=
  by decide +kernel

theorem t11 : nodeE 7 [5, 2030, 841324, 354834872] [3, 1354, 629036, 299110120] [3, 1, 3, 3, 4, 0, 2] = true :=
  by decide +kernel

theorem t13 : nodeE 7 [4, 1724, 747688, 326182256] [3, 1318, 605708, 287761048] [1, 2, 3, 3, 4, 0, 2] = true :=
  by decide +kernel

theorem t16 : nodeE 8 [5, 2104, 892088, 381054256] [5, 2002, 839636, 367764424] [2, 1, 0, 4, 3, 4, 0, 2] = true :=
  by decide +kernel

theorem t18 : nodeE 7 [5, 2104, 892088, 381054256] [4, 1696, 746000, 339111808] [2, 0, 4, 3, 4, 0, 2] = true :=
  by decide +kernel

theorem t20 : nodeE 8 [5, 2104, 892088, 381054256] [7, 2510, 964276, 396662648] [0, 0, 1, 4, 3, 4, 0, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
