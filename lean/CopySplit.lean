import CopyTerminal
import HardPair

namespace BeyondStrassen.CopySplit
open Restriction Matrix CopyTerminal
abbrev Dom := MatrixLower.Domain

def jointInputs {Z : Type} (K : Family Z) (g : Signal (Z × Dom)) :=
  (∃ f, K f ∧ g = fun z => f z.1) ∨
  (∃ f, MatrixLower.inputs f ∧ g = fun z => f z.2)

def port {Z : Type} (r c : Bool) : Signal (Z × Dom) :=
  fun z => entry (MatrixLower.product z.2) r c

def obs {Z : Type} (D : Bool → Bool → Bool) (r c : Bool)
    (items : List (Bool × Signal Z)) (g : Signal (Z × Dom)) :=
  (∃ a b, g = plus (port a b) (scale (D a b) (port r c))) ∨
  (∃ o ∈ items, g = plus (fun z => o.2 z.1) (scale o.1 (port r c)))

end BeyondStrassen.CopySplit
