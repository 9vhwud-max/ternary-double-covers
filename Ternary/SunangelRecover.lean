import Ternary.SunangelHull

/-! Evaluate the completed box by the parity of the original edge trace. -/
namespace Ternary.Sunangel
open Lower Chart
set_option maxHeartbeats 4690000
set_option maxRecDepth 4696

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
theorem fixes (e : key b=key c) : hull b c=c := (shape (clique e)).2.2.1 e

theorem cell (v : live b c) (p : Point d) :
    inter b (hull b c) p=inter b c p := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨i,p⟩ := p
    obtain ⟨g,k⟩ := meet_head v
    have e := ((table s t g).2.2.2.2 i).1
    rw [hull,Forktail.product,Forktail.product,ih k p]
    unfold Forktail.cell
    rw [e]

theorem recover (v : live b c) (p : Point d) :
    lit (test b p) b c=hit (hull b c) p := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨i,p⟩ := p
    obtain ⟨g,k⟩ := meet_head v
    have e := ((table s t g).2.2.2.2 i).2
    have f := ih k p
    unfold lit at f ⊢
    rw [test,Forktail.row,Nat.mul_mod,e,f]
    change ((completeSide s t).hit i * hit (hull b c) p)%2=
      (completeSide s t).hit i * hit (hull b c) p
    have w := CometCore.hitBit (d:=d+1) (completeSide s t,hull b c) (i,p)
    change hit (d:=d+1) (completeSide s t,hull b c) (i,p)%2=_
    exact Nat.mod_eq_of_lt (by omega)

end Ternary.Sunangel
