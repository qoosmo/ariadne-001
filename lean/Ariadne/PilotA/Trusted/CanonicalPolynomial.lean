import Ariadne.PilotA.Trusted.Field

namespace Ariadne.PilotA.Trusted

universe u

def validInput {F : Type u} [Field F] (coeffs r : List F) : Prop :=
  coeffs.length = 2 ^ r.length

def variableBit (j k : Nat) : Bool :=
  j.testBit k

def monomialAt {F : Type u} [Field F] (r : List F) (j : Nat) : F :=
  (List.range r.length).foldl
    (fun acc k => if variableBit j k then acc * r.getD k 0 else acc)
    1

def evalCanonical {F : Type u} [Field F] (coeffs r : List F) : F :=
  (List.range coeffs.length).foldl
    (fun acc j => acc + coeffs.getD j 0 * monomialAt r j)
    0

end Ariadne.PilotA.Trusted
