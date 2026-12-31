import Ternary.TagFibreSwap

/-! Only squares with two rigid ends have to be checked. -/
namespace Ternary.TagFibre
open Cycle Lift
set_option maxHeartbeats 7760000
set_option maxRecDepth 7766

open Rustywing (Hue)
open Snowjay (word)
open Swiftjay (cell)
open Wrenjay (Sees Separates)
open Clayjay (Thin Block)
open Stonjay (projection)
open Birchjay (Sparse)
open Darkjay (Lock)
variable {d : Nat}
open TagWords (Flat Fixed Common)
open TagProfile (Reads)

/-- Every square using this column excludes the same letter. -/
def Only (L : List (Box d)) (i : Fin d) (a : Hue) :=
  ∀ k c e, Block (projection L i k) c e → c=a

theorem rigid {L : List (Box d)} {i j : Fin d} {a b : Hue}
    (h : Sparse L) (s : Block (projection L i j) a b)
    (q : ¬Separates L i j a b) : Only L i a := by
  intro k c e t
  exact Classical.byContradiction fun r => q (TagDensity.separates h s t (Ne.symm r))

theorem both {L : List (Box d)} {i j : Fin d} {a b : Hue}
    (h : Sparse L) (s : Block (projection L i j) a b)
    (q : ¬Separates L i j a b) : Only L i a ∧ Only L j b :=
  ⟨rigid h s q,rigid h (transpose s) (fun r => q (reverse_sep r))⟩

theorem strict {L : List (Box d)} (h : Sparse L)
    (f : ∀ i j, i<j → ∀ a b, Block (projection L i j) a b →
      Only L i a → Only L j b → Separates L i j a b)
    (c : Double L) : 2^d<L.length := by
  apply Birchjay.strict h _ c
  intro i j p a b s
  apply Classical.byContradiction
  intro n
  exact n (f i j p a b s (both h s n).1 (both h s n).2)

end Ternary.TagFibre
