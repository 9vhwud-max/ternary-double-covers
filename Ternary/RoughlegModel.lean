import Ternary.OrangechatCharge

/-! An even all-pair list with a sublist of bounded physical multiplicity. -/
namespace Ternary.Roughleg
open Lower Chart
set_option maxHeartbeats 4720000
set_option maxRecDepth 4726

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
open Sunangel
open Wryneck
open Orangechat
variable {i : Fin (d+1)} {v : Fin 3}
/-- Good entries have multiplicity at most two. The whole list need only be even. -/
structure Model (A B : List (Box d)) : Prop where
  first : Elm.Pure A
  last : Elm.Pure B
  good : ∀ p, tally A p≤2
  even : ∀ p, (tally A p+tally B p)%2=0

theorem in_pairs {b : Box d} (w : Wall.AllPair b) (i : Fin d) :
    isPair (axis b i)=1 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    cases s with
    | one j => contradiction
    | omitOne j =>
      cases i using Fin.cases with
      | zero => rfl
      | succ k => exact ih w k

theorem from_pairs {b : Box d} (w : ∀ i, isPair (axis b i)=1) : Wall.AllPair b := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    have z : isPair s=1 := w 0
    cases s with
    | one j => contradiction
    | omitOne j => exact ih (fun i => w i.succ)

theorem shrink_pure {L : List (Box (d+1))} (v : Fin 3) (i : Fin (d+1))
    (u : Elm.Pure L) : Elm.Pure (restrictList L i v) := by
  intro c m
  obtain ⟨a,g,rfl⟩ := List.mem_map.mp m
  apply from_pairs
  intro j
  obtain ⟨k,f⟩ := Bluethroat.keep_axis i j
  rw [f]
  exact in_pairs (u a (List.mem_filter.mp g).1) k

end Ternary.Roughleg
