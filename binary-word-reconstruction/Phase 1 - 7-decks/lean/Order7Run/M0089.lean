import Order7Split
import Order7Run.M0001
import Order7Run.M0002
import Order7Run.M0086

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t37 : nodeE 7 [5, 2070, 873324, 374050872] [4, 1696, 746000, 339111808] [3, 0, 2, 4, 4, 0, 2] = true :=
  nodeE_split 7 (by decide) [([5, 2070, 873324, 374050872], [5, 1968, 819984, 359235456], [1, 3, 0, 2, 4, 4, 0, 2])]
    (by decide +kernel) ⟨t36, trivial⟩

theorem t41 : nodeE 7 [4, 1764, 779688, 345398256] [5, 1966, 816308, 356415352] [0, 1, 2, 4, 4, 0, 2] = true :=
  nodeE_split 7 (by decide) [([5, 2036, 853672, 365521904], [5, 1966, 816308, 356415352], [3, 0, 1, 2, 4, 4, 0, 2])]
    (by decide +kernel) ⟨t40, trivial⟩

theorem t43 : nodeE 7 [4, 1764, 779688, 345398256] [4, 1660, 722672, 327762736] [1, 1, 2, 4, 4, 0, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1764, 779688, 345398256], [5, 1932, 796656, 347886384], [1, 1, 1, 2, 4, 4, 0, 2])]
    (by decide +kernel) ⟨t42, trivial⟩

theorem t47 : nodeE 7 [5, 2144, 924088, 400270256] [6, 2308, 933272, 396417040] [0, 0, 3, 4, 4, 0, 2] = true :=
  nodeE_split 7 (by decide) [([5, 2144, 924088, 400270256], [7, 2580, 1007256, 416540688], [1, 0, 0, 3, 4, 4, 0, 2])]
    (by decide +kernel) ⟨t46, trivial⟩

theorem t54 : nodeE 5 [2, 800, 320800, 128960000] [1, 506, 256036, 129554216] [3, 3, 2, 1, 2] = true :=
  nodeE_split 5 (by decide) [([4, 1484, 554728, 208963376], [1, 506, 256036, 129554216], [4, 3, 3, 2, 1, 2])]
    (by decide +kernel) ⟨t53, trivial⟩

theorem t56 : nodeE 6 [3, 1180, 465200, 183832000] [1, 506, 256036, 129554216] [2, 4, 3, 2, 1, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1180, 465200, 183832000], [1, 506, 256036, 129554216], [2, 2, 4, 3, 2, 1, 2])]
    (by decide +kernel) ⟨t55, trivial⟩

theorem t58 : nodeE 7 [4, 1522, 582164, 223833688] [3, 1118, 443308, 186859448] [0, 3, 4, 3, 2, 1, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1522, 582164, 223833688], [4, 1390, 517292, 206983096], [1, 0, 3, 4, 3, 2, 1, 2])]
    (by decide +kernel) ⟨t57, trivial⟩

theorem t63 : nodeE 6 [2, 840, 352800, 148176000] [1, 506, 256036, 129554216] [2, 2, 4, 2, 1, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1146, 446436, 176828616], [1, 506, 256036, 129554216], [3, 2, 2, 4, 2, 1, 2])]
    (by decide +kernel) ⟨t62, trivial⟩

theorem t66 : nodeE 6 [3, 1182, 469764, 188177688] [1, 506, 256036, 129554216] [3, 2, 4, 2, 1, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1182, 469764, 188177688], [1, 506, 256036, 129554216], [2, 3, 2, 4, 2, 1, 2]), ([3, 1182, 469764, 188177688], [2, 812, 349672, 158206832], [1, 3, 2, 4, 2, 1, 2])]
    (by decide +kernel) ⟨t64, t65, trivial⟩

theorem t70 : nodeE 6 [3, 1220, 497200, 203048000] [3, 1190, 489964, 209557592] [0, 3, 4, 2, 1, 2] = true :=
  nodeE_split 6 (by decide) [([5, 1832, 684472, 260353232], [3, 1190, 489964, 209557592], [4, 0, 3, 4, 2, 1, 2])]
    (by decide +kernel) ⟨t69, trivial⟩

end SevenDeck.Order7.Run
