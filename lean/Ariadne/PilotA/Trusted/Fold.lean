import Ariadne.PilotA.Trusted.CanonicalPolynomial

namespace Ariadne.PilotA.Trusted

universe u

def pairFold {F : Type u} [Field F] (a : F) : List F → List F
  | x :: y :: xs => (x + a * y) :: pairFold a xs
  | _ => []

def repeatedFold {F : Type u} [Field F] : List F → List F → List F
  | coeffs, [] => coeffs
  | coeffs, a :: rs => repeatedFold (pairFold a coeffs) rs

def circuitEval {F : Type u} [Field F] (coeffs r : List F) : F :=
  (repeatedFold coeffs r).getD 0 0

end Ariadne.PilotA.Trusted
