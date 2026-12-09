module

public import Erdos128.CertQCols

@[expose] public section

namespace Erdos128

theorem lenC_b_3_c2 : bColSl_3_2.length = 20 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_3_c2 : checkColsRange bSqs_3 40 bColSl_3_2 = true := by decide
theorem lenC_b_3_c3 : bColSl_3_3.length = 20 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_3_c3 : checkColsRange bSqs_3 60 bColSl_3_3 = true := by decide
theorem lenC_b_3_c4 : bColSl_3_4.length = 20 := rfl
set_option maxRecDepth 2048 in
theorem chkC_b_3_c4 : checkColsRange bSqs_3 80 bColSl_3_4 = true := by decide

end Erdos128

end