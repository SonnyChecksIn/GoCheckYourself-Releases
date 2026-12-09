module

public import Erdos128.CertQCols

@[expose] public section

namespace Erdos128

theorem lenC_b_3_c5 : bColSl_3_5.length = 20 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_3_c5 : checkColsRange bSqs_3 100 bColSl_3_5 = true := by decide
theorem lenC_b_3_c6 : bColSl_3_6.length = 20 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_3_c6 : checkColsRange bSqs_3 120 bColSl_3_6 = true := by decide
theorem lenC_b_3_c7 : bColSl_3_7.length = 20 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_3_c7 : checkColsRange bSqs_3 140 bColSl_3_7 = true := by decide
theorem lenC_b_3_c8 : bColSl_3_8.length = 17 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_3_c8 : checkColsRange bSqs_3 160 bColSl_3_8 = true := by decide

end Erdos128

end