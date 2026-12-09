import NistAuditSpec

open NistAuditSpec

theorem planted_fault_dmin_must_fail : mlkem512DMinValid 2140355 = true := by
  decide
