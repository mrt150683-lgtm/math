import Order7Split
import Order7Run.M0006

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t215 : nodeE 8 [3, 1196, 500872, 217345904] [2, 926, 432436, 203642216] [3, 2, 2, 2, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t217 : nodeE 8 [3, 1230, 520524, 225874872] [2, 926, 432436, 203642216] [2, 3, 2, 2, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t220 : nodeE 8 [5, 1810, 691820, 277471240] [4, 1538, 619708, 260947448] [4, 0, 3, 2, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t222 : nodeE 8 [3, 1266, 543852, 237223944] [3, 1232, 526072, 232294832] [2, 1, 3, 2, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t224 : nodeE 8 [3, 1266, 543852, 237223944] [4, 1470, 580404, 243889512] [0, 2, 3, 2, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t227 : nodeE 8 [4, 1608, 660816, 277225632] [6, 2082, 767676, 301194744] [0, 0, 4, 2, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t231 : nodeE 8 [5, 1882, 738908, 300870520] [4, 1610, 666364, 283645592] [3, 3, 0, 3, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t233 : nodeE 8 [5, 1916, 758560, 309399488] [5, 1882, 740348, 303769240] [1, 4, 0, 3, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t236 : nodeE 8 [4, 1576, 645272, 272217904] [4, 1574, 643036, 272296520] [3, 1, 1, 3, 1, 4, 1, 2] = true :=
  by decide +kernel

theorem t238 : nodeE 8 [3, 1304, 571288, 252094256] [4, 1540, 623384, 263767552] [1, 2, 1, 3, 1, 4, 1, 2] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
