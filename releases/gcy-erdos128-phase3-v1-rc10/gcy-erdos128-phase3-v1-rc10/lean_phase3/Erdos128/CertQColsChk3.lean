module

public import Erdos128.CertQCols

@[expose] public section

namespace Erdos128

theorem lenC_b_4_c0 : bColSl_4_0.length = 32 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_4_c0 : checkColsRange bSqs_4 0 bColSl_4_0 = true := by decide
theorem lenC_b_4_c1 : bColSl_4_1.length = 32 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_4_c1 : checkColsRange bSqs_4 32 bColSl_4_1 = true := by decide
theorem lenC_b_4_c2 : bColSl_4_2.length = 32 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_4_c2 : checkColsRange bSqs_4 64 bColSl_4_2 = true := by decide
theorem lenC_b_4_c3 : bColSl_4_3.length = 14 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_4_c3 : checkColsRange bSqs_4 96 bColSl_4_3 = true := by decide

end Erdos128

end