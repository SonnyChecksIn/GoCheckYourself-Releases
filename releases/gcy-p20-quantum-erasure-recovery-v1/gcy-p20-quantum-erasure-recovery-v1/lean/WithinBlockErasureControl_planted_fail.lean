import QuantumErasureKL

namespace QuantumErasure

example :
    mul (mul (transpose W) (pairUnit 0 1 0 0 1 1)) W 0 1 = 0 := by
  decide

end QuantumErasure
