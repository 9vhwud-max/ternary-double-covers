import Ternary.TagWordsCommon

/-! Three forced letters in one column force separation in every column. -/
namespace Ternary.TagProfile
open Cycle Lift
set_option maxHeartbeats 7740000
set_option maxRecDepth 7746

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

def Reads (L : List (Box d)) (i j : Fin d) (a b : Hue) (k : Fin d) :=
  ∀ z, Fixed L i j a b k z

theorem opposite {L : List (Box d)} {i j k l : Fin d} {a b t : Hue}
    (h : Sparse L) (w : Reads L i j a b k) (f : Common L i j a b l t) :
    False := by
  obtain ⟨z,n⟩ := (h l k).1 t
  obtain ⟨x,y,p,q,r⟩ := w z
  obtain ⟨c,m,e⟩ := f x y p q
  exact n ⟨c,m.1,e,r c m⟩

theorem distinct {L : List (Box d)} {i j k : Fin d} {a b : Hue}
    (h : Sparse L) (s : Block (projection L i j) a b) (w : Reads L i j a b k) :
    Separates L i j a b := by
  intro l _ _
  apply Classical.byContradiction
  intro n
  have f : Flat L i j a b l := by
    intro x y p q
    exact Classical.byContradiction (fun m => n ⟨x,y,m,p,q⟩)
  obtain ⟨_,u⟩ := TagWords.common h s f
  exact opposite h w u

end Ternary.TagProfile
