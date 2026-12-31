import Ternary.TagDensityCost

/-! Reversing the ordered pair preserves separation. -/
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

theorem transpose {L : List (Box d)} {i j : Fin d} {a b : Hue}
    (s : Block (projection L i j) a b) : Block (projection L j i) b a := by
  intro x y p q
  obtain ⟨f,h,r,t⟩ := s y x q p
  exact ⟨f,h,t,r⟩

theorem reflect {L : List (Box d)} {i j l : Fin d} {a b t : Hue}
    (s : Sees L i j a b l t) : Sees L j i b a l t := by
  obtain ⟨x,y,p,r⟩ := s
  refine ⟨y,x,p.symm,?_⟩
  intro c h
  exact r c ⟨h.1,congrArg Prod.swap h.2⟩

theorem reverse_sep {L : List (Box d)} {i j : Fin d} {a b : Hue}
    (s : Separates L i j a b) : Separates L j i b a := by
  intro l p q
  obtain ⟨t,u,v,x,y⟩ := s l q p
  exact ⟨t,u,v,reflect x,reflect y⟩

end Ternary.TagFibre
