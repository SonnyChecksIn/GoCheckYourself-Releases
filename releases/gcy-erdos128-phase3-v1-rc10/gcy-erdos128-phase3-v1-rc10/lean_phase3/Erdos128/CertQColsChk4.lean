module

public import Erdos128.CertQCols

@[expose] public section

namespace Erdos128

theorem lenC_b_5_c0 : bColSl_5_0.length = 44 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_5_c0 : checkColsRange bSqs_5 0 bColSl_5_0 = true := by decide
theorem lenC_b_5_c1 : bColSl_5_1.length = 37 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_5_c1 : checkColsRange bSqs_5 44 bColSl_5_1 = true := by decide
theorem lenC_b_6_c0 : bColSl_6_0.length = 53 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_6_c0 : checkColsRange bSqs_6 0 bColSl_6_0 = true := by decide
theorem lenC_b_6_c1 : bColSl_6_1.length = 14 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_6_c1 : checkColsRange bSqs_6 53 bColSl_6_1 = true := by decide

end Erdos128

end