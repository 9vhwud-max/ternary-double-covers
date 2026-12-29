import Ternary.CitrilfinchTriple

/-! Exact integer offset required for a list of equal exceptions. -/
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

def peak (k : Nat) : Nat :=
  if k=0 then 2 else if k=1 ∨ k=4 then 2*k+1 else 2*k

def base (q k : Nat) := if q=0 then peak k else peak k-1-q

def price (q : Nat) : Nat → Nat
  | 0 => base q 0
  | k+1 => max (base q (k+1)) (3*price q k/2)

theorem peak_bound (a : Elm.Pure A) (p : CometCore.Twice A) :
    A.length≤peak d := by
  by_cases e : 0<A.length
  · obtain ⟨t,v,_⟩ := Tilia.profile a p e
    have := v.size_upper
    unfold peak
    split <;> try split
    all_goals omega
  omega

theorem flat_peak (h : Model A B) (w : Flat B) (n : 0<B.length) :
    A.length+B.length%2≤peak d := by
  by_cases e : B.length%2=0
  · rw [e,Nat.add_zero]
    exact peak_bound h.first (flat_even h w n e)
  obtain ⟨c,m⟩ := List.exists_mem_of_length_pos n
  have u : Elm.Pure (c::A) := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl|q
    · exact h.last _ m
    · exact h.first _ q
  have := peak_bound u (flat_odd h w m (by omega))
  rw [List.length_cons] at this
  omega

theorem base_le (q k : Nat) : base q k ≤ price q k := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => rw [price];exact Nat.le_max_left _ _

theorem flat_price (h : Model A B) (w : Flat B) (n : 0<B.length) (q : Nat) :
    A.length≤q*B.length+price q d := by
  have r := flat_peak h w n
  have s := base_le q d
  unfold base at s
  by_cases z : q=0
  · rw [ite_eq_left z] at s
    omega
  rw [ite_eq_right z] at s
  by_cases t : B.length=1
  · rw [t] at r ⊢
    omega
  have := Nat.mul_le_mul_left q (show 2≤B.length by omega)
  omega

end Ternary.Citrilfinch
