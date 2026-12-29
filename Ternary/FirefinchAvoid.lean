import Ternary.FirefinchProtected

/-! A three-unit shortage including activity evades every one-box repair. -/
namespace Ternary.Firefinch
open Lower Chart
set_option maxHeartbeats 3310000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
open Crake
variable {Q : List (Box d)} {e : Nat}
def Hot (A M : List (Box d)) (X : Path (Fin d)) :=
  mass id A X+mass id M X+3≤2^(d-X.length)+unit (0<mass id A X)

theorem avoids (s : Valid X) (p : FlareCut.Balanced A) (q : Weka.Below A)
    (b : X≠[]) (t : Accepts A M X 1) (u : Hot A M X) (a : Box d) :
    ∃ x, Along X x ∧ External X x ∧ Crossed A M X x ∧ Active.count [a] x=0 := by
  apply Classical.byContradiction
  intro g
  have v : Mends A M [a] X 1 := by
    intro w y h c
    exact Nat.pos_of_ne_zero (fun e => g ⟨w,y,h.resolve_left (by decide),c,e⟩)
  have := Firefinch.charge s p q b (by decide) t v
  have m := limit [a] X
  rw [List.length_singleton] at m
  unfold Hot at u
  omega

theorem supplied (t : CheckAt A M 1) (X : Path (Fin d)) : Accepts A M X 1 := by
  intro w _ b
  obtain ⟨i,_,h⟩ := b.resolve_left (by decide)
  exact t _ (.inr ⟨i,h⟩)

theorem strain (r : Bullfinch.Stress A M) (s : Valid X) (b : X≠[])
    (u : Hot A M X) (a : Box d) :
    ∃ x, Along X x ∧ External X x ∧ Crossed A M X x ∧ Active.count [a] x=0 :=
  avoids s r.even r.below b (supplied r.tests X) u a

end Ternary.Firefinch
