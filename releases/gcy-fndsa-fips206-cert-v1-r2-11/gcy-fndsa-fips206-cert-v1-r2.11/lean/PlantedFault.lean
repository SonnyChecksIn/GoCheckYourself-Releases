import FndsaChecker
import Certs512

open FndsaChecker
open Certs512

set_option maxRecDepth 262144

theorem planted_b32_should_fail : checkRenyiLossUpper fndsa512 32 2 1 1 = true := by decide
