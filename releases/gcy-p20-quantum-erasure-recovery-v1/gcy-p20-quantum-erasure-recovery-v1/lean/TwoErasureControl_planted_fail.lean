import QuantumErasureKL

namespace QuantumErasure

example :
    mul (mul (transpose W) pairProjector02) W 0 0 =
      mul (mul (transpose W) pairProjector02) W 1 1 := by
  decide

end QuantumErasure
