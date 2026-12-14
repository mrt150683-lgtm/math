import Order7Split
import Order7Run.M0084

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem t2010 : nodeE 6 [4, 1826, 870772, 431266904] [5, 2270, 1035724, 474952472] [3, 3, 0, 0, 1, 4] = true :=
  by decide +kernel

theorem t2012 : nodeE 6 [4, 1864, 898208, 446137216] [6, 2612, 1152688, 514954160] [1, 4, 0, 0, 1, 4] = true :=
  by decide +kernel

theorem t2015 : nodeE 6 [3, 1446, 726372, 376394904] [5, 2230, 1003724, 455736472] [3, 1, 1, 0, 1, 4] = true :=
  by decide +kernel

theorem t2017 : nodeE 5 [2, 1104, 609408, 336393216] [6, 2610, 1148124, 510608472] [0, 1, 0, 1, 4] = true :=
  by decide +kernel

end SevenDeck.Order7.Run
