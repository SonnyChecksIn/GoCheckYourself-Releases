import LadderSpec

namespace LadderCerts

structure CertRow where
  instId : Nat
  dim : Nat
  rank : Nat
  q : Nat
  tag : Nat
  rLow : Nat
  rUpper : Nat
  gammaMilli : Nat
  deriving DecidableEq

def rowValid (c : CertRow) : Bool :=
  (0 < c.dim) && (0 < c.rank) && (c.rank < c.dim) &&
  (c.q == 3329 || c.q == 7681 || c.q == 12289) &&
  (0 < c.rLow) && (c.rLow < c.rUpper) &&
  (1000000 * c.rUpper <= c.gammaMilli * c.gammaMilli * c.rLow) &&
  (if c.tag == 3 then (c.rLow + 1 == c.rUpper) else (c.tag == 5))

def allCerts : List CertRow := [
  { instId := 0, dim := 32, rank := 3, q := 3329, tag := 3, rLow := 2967466, rUpper := 2967467, gammaMilli := 1001 },
  { instId := 1, dim := 32, rank := 3, q := 3329, tag := 3, rLow := 5516685, rUpper := 5516686, gammaMilli := 1001 },
  { instId := 2, dim := 32, rank := 3, q := 3329, tag := 3, rLow := 6318844, rUpper := 6318845, gammaMilli := 1001 },
  { instId := 3, dim := 32, rank := 16, q := 3329, tag := 3, rLow := 8521, rUpper := 8522, gammaMilli := 1001 },
  { instId := 4, dim := 32, rank := 3, q := 3329, tag := 3, rLow := 5020020, rUpper := 5020021, gammaMilli := 1001 },
  { instId := 5, dim := 32, rank := 16, q := 3329, tag := 3, rLow := 5732, rUpper := 5733, gammaMilli := 1001 },
  { instId := 6, dim := 32, rank := 3, q := 7681, tag := 3, rLow := 25611283, rUpper := 25611284, gammaMilli := 1001 },
  { instId := 7, dim := 32, rank := 3, q := 7681, tag := 3, rLow := 25471312, rUpper := 25471313, gammaMilli := 1001 },
  { instId := 8, dim := 32, rank := 3, q := 7681, tag := 3, rLow := 23166800, rUpper := 23166801, gammaMilli := 1001 },
  { instId := 9, dim := 32, rank := 16, q := 7681, tag := 3, rLow := 12679, rUpper := 12680, gammaMilli := 1001 },
  { instId := 10, dim := 32, rank := 3, q := 7681, tag := 3, rLow := 24613178, rUpper := 24613179, gammaMilli := 1001 },
  { instId := 11, dim := 32, rank := 16, q := 7681, tag := 3, rLow := 18519, rUpper := 18520, gammaMilli := 1001 },
  { instId := 12, dim := 32, rank := 3, q := 12289, tag := 3, rLow := 53511605, rUpper := 53511606, gammaMilli := 1001 },
  { instId := 13, dim := 32, rank := 3, q := 12289, tag := 3, rLow := 59387528, rUpper := 59387529, gammaMilli := 1001 },
  { instId := 14, dim := 32, rank := 3, q := 12289, tag := 3, rLow := 59570548, rUpper := 59570549, gammaMilli := 1001 },
  { instId := 15, dim := 32, rank := 16, q := 12289, tag := 3, rLow := 32796, rUpper := 32797, gammaMilli := 1001 },
  { instId := 16, dim := 32, rank := 3, q := 12289, tag := 3, rLow := 58936430, rUpper := 58936431, gammaMilli := 1001 },
  { instId := 17, dim := 32, rank := 16, q := 12289, tag := 3, rLow := 28600, rUpper := 28601, gammaMilli := 1001 },
  { instId := 18, dim := 40, rank := 4, q := 3329, tag := 3, rLow := 5789930, rUpper := 5789931, gammaMilli := 1001 },
  { instId := 19, dim := 40, rank := 4, q := 3329, tag := 3, rLow := 5740802, rUpper := 5740803, gammaMilli := 1001 },
  { instId := 20, dim := 40, rank := 20, q := 3329, tag := 3, rLow := 9891, rUpper := 9892, gammaMilli := 1001 },
  { instId := 21, dim := 40, rank := 4, q := 3329, tag := 3, rLow := 5670936, rUpper := 5670937, gammaMilli := 1001 },
  { instId := 22, dim := 40, rank := 20, q := 3329, tag := 3, rLow := 7608, rUpper := 7609, gammaMilli := 1001 },
  { instId := 23, dim := 40, rank := 4, q := 7681, tag := 3, rLow := 27739353, rUpper := 27739354, gammaMilli := 1001 },
  { instId := 24, dim := 40, rank := 4, q := 7681, tag := 3, rLow := 27928947, rUpper := 27928948, gammaMilli := 1001 },
  { instId := 25, dim := 40, rank := 20, q := 7681, tag := 3, rLow := 22606, rUpper := 22607, gammaMilli := 1001 },
  { instId := 26, dim := 40, rank := 4, q := 7681, tag := 3, rLow := 27556196, rUpper := 27556197, gammaMilli := 1001 },
  { instId := 27, dim := 40, rank := 20, q := 7681, tag := 3, rLow := 16988, rUpper := 16989, gammaMilli := 1001 },
  { instId := 28, dim := 40, rank := 4, q := 12289, tag := 3, rLow := 65343163, rUpper := 65343164, gammaMilli := 1001 },
  { instId := 29, dim := 40, rank := 4, q := 12289, tag := 3, rLow := 55598889, rUpper := 55598890, gammaMilli := 1001 },
  { instId := 30, dim := 40, rank := 20, q := 12289, tag := 3, rLow := 34631, rUpper := 34632, gammaMilli := 1001 },
  { instId := 31, dim := 40, rank := 4, q := 12289, tag := 3, rLow := 49621164, rUpper := 49621165, gammaMilli := 1001 },
  { instId := 32, dim := 40, rank := 20, q := 12289, tag := 3, rLow := 32626, rUpper := 32627, gammaMilli := 1001 },
  { instId := 33, dim := 48, rank := 5, q := 3329, tag := 3, rLow := 4493540, rUpper := 4493541, gammaMilli := 1001 },
  { instId := 34, dim := 48, rank := 5, q := 3329, tag := 3, rLow := 6299949, rUpper := 6299950, gammaMilli := 1001 },
  { instId := 35, dim := 48, rank := 24, q := 3329, tag := 3, rLow := 10854, rUpper := 10855, gammaMilli := 1001 },
  { instId := 36, dim := 48, rank := 5, q := 3329, tag := 3, rLow := 6623058, rUpper := 6623059, gammaMilli := 1001 },
  { instId := 37, dim := 48, rank := 24, q := 3329, tag := 3, rLow := 10302, rUpper := 10303, gammaMilli := 1001 },
  { instId := 38, dim := 48, rank := 5, q := 7681, tag := 3, rLow := 28931494, rUpper := 28931495, gammaMilli := 1001 },
  { instId := 39, dim := 48, rank := 5, q := 7681, tag := 3, rLow := 30466386, rUpper := 30466387, gammaMilli := 1001 },
  { instId := 40, dim := 48, rank := 24, q := 7681, tag := 3, rLow := 26249, rUpper := 26250, gammaMilli := 1001 },
  { instId := 41, dim := 48, rank := 5, q := 7681, tag := 3, rLow := 31040386, rUpper := 31040387, gammaMilli := 1001 },
  { instId := 42, dim := 48, rank := 24, q := 7681, tag := 3, rLow := 23822, rUpper := 23823, gammaMilli := 1001 },
  { instId := 43, dim := 48, rank := 5, q := 12289, tag := 3, rLow := 66938137, rUpper := 66938138, gammaMilli := 1001 },
  { instId := 44, dim := 48, rank := 5, q := 12289, tag := 3, rLow := 64377106, rUpper := 64377107, gammaMilli := 1001 },
  { instId := 45, dim := 48, rank := 24, q := 12289, tag := 3, rLow := 43879, rUpper := 43880, gammaMilli := 1001 },
  { instId := 46, dim := 48, rank := 5, q := 12289, tag := 3, rLow := 68858787, rUpper := 68858788, gammaMilli := 1001 },
  { instId := 47, dim := 48, rank := 24, q := 12289, tag := 3, rLow := 38993, rUpper := 38994, gammaMilli := 1001 },
  { instId := 48, dim := 52, rank := 7, q := 3329, tag := 3, rLow := 4431900, rUpper := 4431901, gammaMilli := 1001 },
  { instId := 49, dim := 52, rank := 26, q := 3329, tag := 3, rLow := 12461, rUpper := 12462, gammaMilli := 1001 },
  { instId := 50, dim := 52, rank := 7, q := 7681, tag := 3, rLow := 18637979, rUpper := 18637980, gammaMilli := 1001 },
  { instId := 51, dim := 52, rank := 26, q := 12289, tag := 3, rLow := 46810, rUpper := 46811, gammaMilli := 1001 },
  { instId := 52, dim := 52, rank := 7, q := 3329, tag := 3, rLow := 4222565, rUpper := 4222566, gammaMilli := 1001 },
  { instId := 53, dim := 56, rank := 7, q := 3329, tag := 3, rLow := 5254479, rUpper := 5254480, gammaMilli := 1001 },
  { instId := 54, dim := 56, rank := 28, q := 7681, tag := 3, rLow := 30771, rUpper := 30772, gammaMilli := 1001 },
  { instId := 55, dim := 56, rank := 7, q := 12289, tag := 3, rLow := 52669130, rUpper := 52669131, gammaMilli := 1001 },
  { instId := 56, dim := 60, rank := 8, q := 3329, tag := 3, rLow := 5091428, rUpper := 5091429, gammaMilli := 1001 },
  { instId := 57, dim := 60, rank := 30, q := 7681, tag := 5, rLow := 28021, rUpper := 34425, gammaMilli := 1109 },
  { instId := 58, dim := 60, rank := 8, q := 12289, tag := 5, rLow := 44927550, rUpper := 49056496, gammaMilli := 1045 },
  { instId := 59, dim := 64, rank := 8, q := 3329, tag := 5, rLow := 4319519, rUpper := 6074880, gammaMilli := 1186 },
  { instId := 60, dim := 64, rank := 32, q := 12289, tag := 5, rLow := 37052, rUpper := 58515, gammaMilli := 1257 },
  { instId := 61, dim := 68, rank := 9, q := 3329, tag := 5, rLow := 3418732, rUpper := 5407140, gammaMilli := 1258 },
  { instId := 62, dim := 68, rank := 34, q := 7681, tag := 5, rLow := 20512, rUpper := 37125, gammaMilli := 1346 },
  { instId := 63, dim := 72, rank := 10, q := 3329, tag := 5, rLow := 2879642, rUpper := 6085188, gammaMilli := 1454 },
  { instId := 64, dim := 72, rank := 36, q := 12289, tag := 5, rLow := 28980, rUpper := 61134, gammaMilli := 1453 }
]

theorem cert_count_65 : allCerts.length = 65 := by decide

theorem all_certs_valid : allCerts.all rowValid = true := by decide

theorem c10c_anchor_exact :
    rowValid { instId := 0, dim := 32, rank := 3, q := 3329, tag := 3, rLow := 2967466, rUpper := 2967467, gammaMilli := 1001 } = true := by decide

theorem last_gap_rational_bound :
    1000000 * 61134 <= 1453 * 1453 * 28980 := by decide

end LadderCerts
