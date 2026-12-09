/- Author: Sonny. Official NIST known-answer values, transcribed from SHA256.pdf.
   Author: Sonny. -/
import ShaReference
set_option autoImplicit false
namespace GCY.Sha256Reference
def nistOne := ascii "abc"
def nistOneExpected : Nat :=
  0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
def nistTwo := ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
def nistTwoExpected : Nat :=
  0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1
-- COMPUTED diagnostics. These commands are not proofs.
#eval ("NIST one block", nistOne.length, (pad nistOne).size / 64,
  hashNat nistOne, hashNat nistOne == nistOneExpected)
#eval ("NIST two blocks", nistTwo.length, (pad nistTwo).size / 64,
  hashNat nistTwo, hashNat nistTwo == nistTwoExpected)
end GCY.Sha256Reference
