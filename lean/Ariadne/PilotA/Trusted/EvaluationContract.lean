import Ariadne.PilotA.Trusted.Fold

namespace Ariadne.PilotA.Trusted

universe u

def indexConvention : String :=
  "coefficient bit 0 corresponds to x_1 and r[0]; bit k corresponds to x_(k+1) and r[k]"

def oneFoldPreservationStatement {F : Type u} [Field F] : Prop :=
  ∀ (a : F) (tail coeffs : List F),
    coeffs.length = 2 ^ (tail.length + 1) →
    evalCanonical coeffs (a :: tail) =
      evalCanonical (pairFold a coeffs) tail

def lengthInvariantStatement {F : Type u} [Field F] : Prop :=
  ∀ (coeffs r : List F),
    validInput coeffs r →
    (repeatedFold coeffs r).length = 1

def evaluationCorrectnessStatement {F : Type u} [Field F] : Prop :=
  ∀ (coeffs r : List F),
    validInput coeffs r →
    circuitEval coeffs r = evalCanonical coeffs r

def rustEvalCircuitEqualsEvalNaiveStatement {F : Type u} [Field F] : Prop :=
  evaluationCorrectnessStatement (F := F)

end Ariadne.PilotA.Trusted
