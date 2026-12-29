import Ternary.CitrilfinchPeak

/-! All integer slopes for an unrestricted list of exceptions. -/
namespace Ternary.Citrilfinch
open Lower Chart
set_option maxHeartbeats 4740000
set_option maxRecDepth 4746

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

open Roughleg

open Bluegill

theorem frontier (h : Model A B) (n : 0<B.length) (q : Nat) :
    A.length≤q*B.length+price q d := by
  induction d with
  | zero => exact flat_price h flat_zero n q
  | succ d ih =>
    by_cases e : Flat B
    · exact flat_price h e n q
    obtain ⟨i,f⟩ := spreading h.last e
    have u (v : Fin 3) : 1*Roughleg.part A i v≤q*Roughleg.part B i v + price q d := by
      rw [Nat.one_mul]
      exact ih (h.slice i v) (f v)
    have z := combine h i u
    rw [price]
    omega

theorem exact_slope (h : Model A B) (n : 0<B.length) (k : 0<d) :
    A.length≤2*d*B.length := by
  by_cases e : Flat B
  · have := offset h e n (j:=0) k
    omega
  have t : 2≤B.length := by
    cases B with
    | nil => contradiction
    | cons a B =>
      cases B with
      | nil =>
        exact False.elim (e (by intro x v y w;simp at v w;exact v.trans w.symm))
      | cons b B => simp
  have v := interpolate h n (j:=1) k
  have r : 2*d*B.length=2*(d-1)*B.length+2*B.length := by
    rw [←Nat.add_mul,show 2*(d-1)+2=2*d by omega]
  omega

end Ternary.Citrilfinch
