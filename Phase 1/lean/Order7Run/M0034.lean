import Order7Split
import Order7Run.M0031

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t791 : nodeE 8 [4, 1610, 666364, 283645592] [5, 1882, 738908, 300870520] [1, 1, 4, 1, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t795 : nodeE 8 [6, 2082, 767676, 301194744] [4, 1608, 660816, 277225632] [4, 4, 0, 2, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t798 : nodeE 8 [4, 1470, 580404, 243889512] [3, 1266, 543852, 237223944] [4, 2, 1, 2, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t800 : nodeE 8 [3, 1232, 526072, 232294832] [3, 1266, 543852, 237223944] [2, 3, 1, 2, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t802 : nodeE 8 [4, 1538, 619708, 260947448] [5, 1810, 691820, 277471240] [0, 4, 1, 2, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t805 : nodeE 8 [2, 926, 432436, 203642216] [3, 1230, 520524, 225874872] [2, 1, 2, 2, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t807 : nodeE 8 [2, 926, 432436, 203642216] [3, 1196, 500872, 217345904] [1, 2, 2, 2, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t811 : nodeE 8 [3, 1306, 576836, 258514216] [4, 1608, 660816, 277225632] [2, 2, 0, 3, 3, 0, 3, 2] = true :=
  by decide +kernel

theorem t813 : nodeE 7 [3, 1306, 576836, 258514216] [5, 1914, 754452, 305878248] [1, 0, 3, 3, 0, 3, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
