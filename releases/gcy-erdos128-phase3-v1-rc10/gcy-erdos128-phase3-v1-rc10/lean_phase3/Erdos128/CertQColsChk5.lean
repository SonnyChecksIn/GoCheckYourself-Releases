module

public import Erdos128.CertQCols

@[expose] public section

namespace Erdos128

theorem lenC_b_7_c0 : bColSl_7_0.length = 51 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_7_c0 : checkColsRange bSqs_7 0 bColSl_7_0 = true := by decide
theorem lenC_b_7_c1 : bColSl_7_1.length = 19 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_7_c1 : checkColsRange bSqs_7 51 bColSl_7_1 = true := by decide
theorem lenC_b_8_c0 : bColSl_8_0.length = 57 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_8_c0 : checkColsRange bSqs_8 0 bColSl_8_0 = true := by decide
theorem lenC_b_9_c0 : bColSl_9_0.length = 46 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_9_c0 : checkColsRange bSqs_9 0 bColSl_9_0 = true := by decide
theorem lenC_b_10_c0 : bColSl_10_0.length = 56 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_10_c0 : checkColsRange bSqs_10 0 bColSl_10_0 = true := by decide

end Erdos128

end