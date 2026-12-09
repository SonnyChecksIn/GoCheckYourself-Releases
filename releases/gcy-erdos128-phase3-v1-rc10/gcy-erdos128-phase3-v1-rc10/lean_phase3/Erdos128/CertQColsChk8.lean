module

public import Erdos128.CertQCols

@[expose] public section

namespace Erdos128

theorem lenC_l_11_c0 : lColSl_11_0.length = 57 := rfl
set_option maxRecDepth 2048 in
theorem chkC_l_11_c0 : checkColsRange lSqs_11 0 lColSl_11_0 = true := by decide
theorem lenC_l_12_c0 : lColSl_12_0.length = 57 := rfl
set_option maxRecDepth 2048 in
theorem chkC_l_12_c0 : checkColsRange lSqs_12 0 lColSl_12_0 = true := by decide

end Erdos128

end