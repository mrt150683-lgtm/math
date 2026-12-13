import Order7Split
import Order7Run.M0040
import Order7Run.M0041
import Order7Run.M0042
import Order7Run.M0114

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t948 : nodeE 7 [3, 1118, 443308, 186859448] [3, 1220, 497200, 203048000] [4, 2, 1, 0, 2, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1118, 443308, 186859448], [3, 1220, 497200, 203048000], [2, 4, 2, 1, 0, 2, 3, 2])]
    (by decide +kernel) ⟨t947, trivial⟩

theorem t951 : nodeE 7 [2, 848, 373000, 169555904] [3, 1220, 497200, 203048000] [2, 3, 1, 0, 2, 3, 2] = true :=
  nodeE_split 7 (by decide) [([3, 1120, 446984, 189679552], [3, 1220, 497200, 203048000], [3, 2, 3, 1, 0, 2, 3, 2])]
    (by decide +kernel) ⟨t950, trivial⟩

theorem t955 : nodeE 6 [3, 1190, 489964, 209557592] [3, 1220, 497200, 203048000] [4, 1, 0, 2, 3, 2] = true :=
  nodeE_split 6 (by decide) [([3, 1190, 489964, 209557592], [5, 1832, 684472, 260353232], [0, 4, 1, 0, 2, 3, 2])]
    (by decide +kernel) ⟨t954, trivial⟩

theorem t959 : nodeE 6 [1, 506, 256036, 129554216] [3, 1182, 469764, 188177688] [1, 2, 0, 2, 3, 2] = true :=
  nodeE_split 6 (by decide) [([1, 506, 256036, 129554216], [3, 1182, 469764, 188177688], [2, 1, 2, 0, 2, 3, 2]), ([2, 812, 349672, 158206832], [3, 1182, 469764, 188177688], [3, 1, 2, 0, 2, 3, 2])]
    (by decide +kernel) ⟨t957, t958, trivial⟩

theorem t961 : nodeE 6 [1, 506, 256036, 129554216] [2, 840, 352800, 148176000] [2, 2, 0, 2, 3, 2] = true :=
  nodeE_split 6 (by decide) [([1, 506, 256036, 129554216], [3, 1146, 446436, 176828616], [1, 2, 2, 0, 2, 3, 2])]
    (by decide +kernel) ⟨t960, trivial⟩

theorem t966 : nodeE 7 [3, 1118, 443308, 186859448] [4, 1522, 582164, 223833688] [4, 1, 0, 1, 2, 3, 2] = true :=
  nodeE_split 7 (by decide) [([4, 1390, 517292, 206983096], [4, 1522, 582164, 223833688], [3, 4, 1, 0, 1, 2, 3, 2])]
    (by decide +kernel) ⟨t965, trivial⟩

theorem t969 : nodeE 6 [1, 506, 256036, 129554216] [3, 1180, 465200, 183832000] [2, 0, 1, 2, 3, 2] = true :=
  nodeE_split 6 (by decide) [([1, 506, 256036, 129554216], [3, 1180, 465200, 183832000], [2, 2, 0, 1, 2, 3, 2])]
    (by decide +kernel) ⟨t968, trivial⟩

theorem t972 : nodeE 5 [1, 506, 256036, 129554216] [2, 800, 320800, 128960000] [1, 1, 2, 3, 2] = true :=
  nodeE_split 5 (by decide) [([1, 506, 256036, 129554216], [4, 1484, 554728, 208963376], [0, 1, 1, 2, 3, 2])]
    (by decide +kernel) ⟨t971, trivial⟩

theorem t977 : nodeE 7 [6, 2308, 933272, 396417040] [5, 2144, 924088, 400270256] [4, 4, 1, 0, 0, 4, 2] = true :=
  nodeE_split 7 (by decide) [([7, 2580, 1007256, 416540688], [5, 2144, 924088, 400270256], [3, 4, 4, 1, 0, 0, 4, 2])]
    (by decide +kernel) ⟨t976, trivial⟩

theorem t981 : nodeE 7 [4, 1660, 722672, 327762736] [4, 1764, 779688, 345398256] [3, 3, 2, 0, 0, 4, 2] = true :=
  nodeE_split 7 (by decide) [([5, 1932, 796656, 347886384], [4, 1764, 779688, 345398256], [3, 3, 3, 2, 0, 0, 4, 2])]
    (by decide +kernel) ⟨t980, trivial⟩

end SevenDeck.Order7.Run
