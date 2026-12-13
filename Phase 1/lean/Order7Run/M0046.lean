import Order7Split
import Order7Run.M0043

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t1077 : nodeE 8 [4, 1654, 710468, 317942296] [4, 1624, 699344, 316413664] [2, 0, 3, 4, 2, 2, 0, 3] = true :=
  by decide +kernel

theorem t1079 : nodeE 8 [4, 1654, 710468, 317942296] [4, 1590, 679692, 307884696] [1, 1, 3, 4, 2, 2, 0, 3] = true :=
  by decide +kernel

theorem t1084 : nodeE 8 [5, 1962, 808668, 350940600] [4, 1664, 730456, 334104080] [1, 3, 4, 1, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1086 : nodeE 7 [4, 1656, 715032, 322287984] [3, 1392, 656472, 313980432] [2, 4, 1, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1089 : nodeE 9 [4, 1550, 648724, 291060872] [4, 1492, 627272, 286756432] [0, 3, 3, 2, 2, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1092 : nodeE 8 [4, 1584, 668376, 299589840] [3, 1284, 586056, 279232080] [1, 4, 2, 2, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1095 : nodeE 8 [4, 1586, 672052, 302409944] [3, 1318, 605708, 287761048] [3, 1, 3, 2, 3, 2, 0, 3] = true :=
  by decide +kernel

theorem t1097 : nodeE 9 [3, 1314, 598068, 282286296] [3, 1284, 586056, 279232080] [2, 1, 2, 3, 2, 3, 2, 0, 3] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
