import Core
import Data

namespace Fork

/- Compiler-assisted check of every padded local mex identity. -/
set_option maxHeartbeats 0 in
theorem all_checked : sweep digits = true := by native_decide

#print axioms all_checked

end Fork
