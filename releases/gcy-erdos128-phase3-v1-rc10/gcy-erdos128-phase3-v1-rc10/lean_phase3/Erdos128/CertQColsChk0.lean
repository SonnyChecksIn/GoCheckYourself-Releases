module

public import Erdos128.CertQCols

@[expose] public section

namespace Erdos128

theorem lenC_b_0_c0 : bColSl_0_0.length = 7 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_0_c0 : checkColsRange bSqs_0 0 bColSl_0_0 = true := by decide
theorem lenC_b_1_c0 : bColSl_1_0.length = 57 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_1_c0 : checkColsRange bSqs_1 0 bColSl_1_0 = true := by decide
theorem lenC_b_2_c0 : bColSl_2_0.length = 34 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_2_c0 : checkColsRange bSqs_2 0 bColSl_2_0 = true := by decide
theorem lenC_b_3_c0 : bColSl_3_0.length = 20 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_3_c0 : checkColsRange bSqs_3 0 bColSl_3_0 = true := by decide
theorem lenC_b_3_c1 : bColSl_3_1.length = 20 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_3_c1 : checkColsRange bSqs_3 20 bColSl_3_1 = true := by decide

end Erdos128

end