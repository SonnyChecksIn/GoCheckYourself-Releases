/- Author: Sonny.
   Direct FIPS 180-4 reference translation. No priority claim.
   This file defines computation; source fidelity is inspected, not axiomatized. -/
import BooleanLayer

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace GCY.Sha256Reference

open GCY.ShaReference

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
def big0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def big1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def small0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def small1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
def choose (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)
def majority (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def initial : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def pad (m : List Byte) : Array Nat :=
  let bytes := m.map Fin.val
  let bitLength := m.length * 8
  let zeros := (55 + 64 - m.length % 64) % 64
  let tail := (List.range 8).map (fun i => (bitLength / 256 ^ (7 - i)) % 256)
  (bytes ++ [128] ++ List.replicate zeros 0 ++ tail).toArray

def readWord (bytes : Array Nat) (i : Nat) : UInt32 :=
  UInt32.ofNat (bytes[i]! * 16777216 + bytes[i+1]! * 65536 +
    bytes[i+2]! * 256 + bytes[i+3]!)

def schedule (bytes : Array Nat) (offset : Nat) : Array UInt32 :=
  let first := ((List.range 16).map (fun i => readWord bytes (offset + 4 * i))).toArray
  (List.range 48).foldl (fun w _ =>
    let t := w.size
    w.push (small1 w[t-2]! + w[t-7]! + small0 w[t-15]! + w[t-16]!)) first

structure Work where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def round (w k : UInt32) (s : Work) : Work :=
  let t1 := s.h + big1 s.e + choose s.e s.f s.g + k + w
  let t2 := big0 s.a + majority s.a s.b s.c
  {a := t1 + t2, b := s.a, c := s.b, d := s.c,
   e := s.d + t1, f := s.e, g := s.f, h := s.g}

def compress (state : Array UInt32) (bytes : Array Nat) (offset : Nat) : Array UInt32 :=
  let w := schedule bytes offset
  let start : Work :=
    { a := state[0]!, b := state[1]!, c := state[2]!, d := state[3]!
      e := state[4]!, f := state[5]!, g := state[6]!, h := state[7]! }
  let s := (List.range 64).foldl (fun s t => round w[t]! roundConstants[t]! s) start
  #[state[0]! + s.a, state[1]! + s.b, state[2]! + s.c, state[3]! + s.d,
    state[4]! + s.e, state[5]! + s.f, state[6]! + s.g, state[7]! + s.h]

def hashWords (m : List Byte) : Array UInt32 :=
  let bytes := pad m
  (List.range (bytes.size / 64)).foldl (fun s i => compress s bytes (64 * i)) initial

def hashNat (m : List Byte) : Nat :=
  (hashWords m).foldl (fun n w => n * 4294967296 + w.toNat) 0

def referenceH (m : List Byte) : Digest256 :=
  ⟨hashNat m % (2 ^ 256), Nat.mod_lt _ (by decide)⟩

def ascii (s : String) : List Byte :=
  s.toUTF8.data.toList.map (fun b => ⟨b.toNat % 256, Nat.mod_lt _ (by decide)⟩)

end GCY.Sha256Reference
