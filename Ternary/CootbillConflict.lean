import Ternary.MarshwrenLocation

/-! A positive fee yields a pivot at each endpoint of a seven-cycle edge. -/
namespace Ternary.Cootbill
open Lower Chart
set_option maxHeartbeats 4100000
set_option maxRecDepth 4106

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem conflict (h : CometCore.Twice L) (n : count L x=0) (e : 0<Greenlet.fee L x a b) :
    Clash L x a b := Classical.byContradiction fun t => by
  have := Greenlet.waived (safe h n a b) t
  omega

theorem reach (v : Pivot L x a b p) : Can b p := by
  obtain ⟨_,_,y,_,_,_,_,z,_⟩ := v
  exact ⟨y,z.2.2.2.2.2.2.1.2.2⟩

theorem pair (k : Tour L x a b c r s t u) (h : CometCore.Twice L)
    (v : Seven L x) (n : ¬Tri L x) (e : 0<Greenlet.fee L x a b) :
    Pivot L x a b u ∧ Pivot L x b c a := by
  obtain ⟨p,q,i,j,y⟩ := conflict h v.1 e
  have l := k.location h v n i
  have m := k.location h v n j
  have f : Hint L x a b u ∧ Hint L x a b c := by grind
  have bu : ¬Mark b u x :=
    fun m => n ⟨a,b,u,k.ab.2.2,m,k.ua.2.2,k.ab.1,k.bc.1,k.ua.1⟩
  have ac : ¬Mark a c x :=
    fun m => n ⟨a,b,c,k.ab.2.2,k.bc.2.2,mark_rev m,k.ab.1,k.bc.1,k.cr.1⟩
  exact ⟨pivot h v.1 f.1 bu,(pivot h v.1 f.2.rev ac).flip h⟩

end Ternary.Cootbill
