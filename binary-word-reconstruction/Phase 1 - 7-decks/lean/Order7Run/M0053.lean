import Order7Split
import Order7Run.M0050

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1230 : nodeE 8 [4, 1662, 728748, 335462040] [5, 1936, 804440, 354227728] [0, 3, 3, 1, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1233 : nodeE 8 [5, 1970, 826060, 366934760] [5, 2004, 843744, 371285664] [3, 0, 4, 1, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1235 : nodeE 8 [4, 1698, 752076, 346811112] [5, 1970, 824092, 362756696] [1, 1, 4, 1, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1239 : nodeE 8 [5, 1898, 779404, 344236616] [4, 1696, 746000, 339111808] [3, 4, 0, 2, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1242 : nodeE 9 [4, 1558, 666116, 307055032] [3, 1354, 629036, 299110120] [2, 4, 2, 1, 2, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1244 : nodeE 8 [3, 1286, 592132, 286931384] [3, 1354, 629036, 299110120] [3, 2, 1, 2, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1246 : nodeE 9 [3, 1320, 611784, 295460352] [3, 1354, 629036, 299110120] [2, 2, 3, 1, 2, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1248 : nodeE 8 [3, 1320, 611784, 295460352] [4, 1626, 703020, 319233768] [1, 3, 1, 2, 2, 3, 0, 3] = true :=
  by decide +kernel

theorem t1251 : nodeE 8 [2, 1014, 518148, 266807736] [3, 1318, 605708, 287761048] [2, 1, 2, 2, 2, 3, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
