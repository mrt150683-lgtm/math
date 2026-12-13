import Order7Run.R094G0
import Order7Run.R094G1
import Order7Run.R094G2
import Order7Run.R094G3
import Order7Run.R094G4
import Order7Run.R094G5
import Order7Run.R094G6
import Order7Run.R094G7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SevenDeck.Order7.Run
open SevenDeck.Box SevenDeck.Order7

theorem row94 : leafC [false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true] [true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false] = true := by
  show band (validB (mkComp P94 Q94).2.2)
    (check (baseC P94 Q94) (mkComp P94 Q94).2.2 (mkComp P94 Q94).1 (mkComp P94 Q94).2.1 []) = true
  rw [v94, composeTake _ 6 N94 top94
    (Forall_append (Forall_of_all g94_0) (Forall_append (Forall_of_all g94_1) (Forall_append (Forall_of_all g94_2) (Forall_append (Forall_of_all g94_3) (Forall_append (Forall_of_all g94_4) (Forall_append (Forall_of_all g94_5) (Forall_append (Forall_of_all g94_6) (Forall_of_all g94_7))))))))]
  rfl

end SevenDeck.Order7.Run
