import QuantumErasureKL

namespace QuantumErasure

example :
    mul (mul (transpose wrongW) (localUnit 1 0 0)) wrongW 0 0 =
      mul (mul (transpose wrongW) (localUnit 1 0 0)) wrongW 1 1 := by
  decide

end QuantumErasure
