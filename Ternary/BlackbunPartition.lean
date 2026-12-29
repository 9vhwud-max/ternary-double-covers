import Ternary.BlackbunTile

/-! Six physical masks realise the even-row identity on the original cube. -/
namespace Ternary.Blackbun
open Lower Chart
set_option maxHeartbeats 4860000
set_option maxRecDepth 4866

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern

theorem partition {h j k z : Side} {g : Box d} (i : Fin (d+1))
    (p : ∀ v, Row (h.hit v) (j.hit v) (k.hit v))
    (e : SumSide s t z) (q : SumBox a b g) {D : List (Box (d+2))}
    (u : ∀ v y x, tally D (v,extendAt x i y)=
      h.hit v*(s.hit y*hit a x+t.hit y*hit b x)+
      (j.hit v*(t.hit y*hit g x+z.hit y*hit a x)+k.hit v*(s.hit y*hit g x+z.hit y*hit b x))) :
    Pay D 6 := by
  obtain ⟨N,l,f⟩ := (head_tile i h k t b).sum ((head_tile i h j s a).sum
    ((side_tile i j z t a).sum ((side_tile i k z s b).sum
    ((box_tile i k s g a).sum (box_tile i j t g b)))))
  refine ⟨N,l,?_⟩
  rintro ⟨v,x⟩
  obtain ⟨w,y,rfl⟩ := peel i x
  rw [f,u]
  exact six_terms (p v) (side_row e y) (box_row q w)

end Ternary.Blackbun
