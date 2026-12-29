import Ternary.WeaverbirdPerimeter

/-! A joint distance bound and uniqueness for two triples sharing an edge. -/
namespace Ternary.Weaverbird
open Lower Chart
set_option maxHeartbeats 4610000
set_option maxRecDepth 4616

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
variable {v : Box d}
theorem cell_triangle (s t l : Side) (e : kind s=kind t) (f : kind s=kind l) :
    drop s l≤drop s t+drop l t := by
  cases s <;> cases t <;> cases l <;> rename_i i j k <;> revert i j k <;> decide +kernel

theorem triangle (e : key b=key c) (f : key b=key a) :
    depth b a≤depth b c+depth a c := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨l,a⟩ := a
    obtain ⟨x,y⟩ := Prod.mk.inj e
    obtain ⟨p,q⟩ := Prod.mk.inj f
    have := cell_triangle s t l x p
    have := ih y q
    rw [Saltator.depth,Saltator.depth,Saltator.depth]
    omega

open Beardedreedling
theorem shared_pair (e : key b=key c) (f : key b=key a) (g : key b=key v) :
    2*depth a v+3*(clash b c a+clash b c v)≤
      (depth b c+depth b a+depth c a)+(depth b c+depth b v+depth c v) := by
  have := triangle (f.symm.trans (pair e).1.symm) (f.symm.trans g)
  rw [perimeter e f,perimeter e g]
  omega

theorem unique (e : key b=key c) (f : key b=key a) (g : key b=key v)
    (w : ¬Triple b c a) (u : ¬Triple b c v)
    (t : depth b c+depth b a+depth c a=6)
    (s : depth b c+depth b v+depth c v=6) : a=v :=
  (determined e f w t).trans (determined e g u s).symm

end Ternary.Weaverbird
