import Ternary.ShalejayRead

/-! Three opposite positions always provide two different witnesses. -/
namespace Ternary.Shalejay
open Cycle Lift
set_option maxHeartbeats 7590000
set_option maxRecDepth 7596

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord MatrixAt)
open Rainjay (alt away alternatives)
open Limetail (distinct banned)
open Swiftjay (spot cell)
open Snowjay (word)
variable {d k : Nat}
open Clayjay (Thin Block Avoid)
open Stonjay (projection)
open Birchjay (Sparse Distinguished)
open Marshjay (Colors)
open Rushjay (Cap)
open Wrenjay (Sees Separates)

theorem distinguishes {L : List (Box d)} (h : Cap L) {i j : Fin d} {a b : Hue}
    (s : Block (projection L i j) a b) : Separates L i j a b := by
  intro l _ _
  obtain ⟨x,p⟩ := show ∃ x : Hue, x≠a from ⟨_,away a false⟩
  obtain ⟨y,q⟩ := show ∃ y : Hue, y≠b from ⟨_,away b false⟩
  obtain ⟨z,m,n⟩ := Rosejay.third a x
  obtain ⟨t,v,w⟩ := Rosejay.third b y
  obtain ⟨c,C⟩ := Rushjay.nonempty (s x y p q)
  obtain ⟨e,E⟩ := Rushjay.nonempty (s x t p v)
  obtain ⟨f,F⟩ := Rushjay.nonempty (s z y m q)
  have k := reads h s p q C l
  have r := some_diff h C.1 E.1 F.1
    (Rushjay.different C E (fun eq => w (congrArg Prod.snd eq.symm)))
    (Rushjay.different C F (fun eq => n (congrArg Prod.fst eq.symm)))
    (Rushjay.different E F (fun eq => n (congrArg Prod.fst eq.symm))) l
  rcases r with r|r
  · exact ⟨_,_,r,k,reads h s p v E l⟩
  exact ⟨_,_,r,k,reads h s m q F l⟩

theorem all_squares {L : List (Box d)} (h : Cap L) : Distinguished L :=
  fun _ _ _ _ _ s => distinguishes h s

end Ternary.Shalejay
