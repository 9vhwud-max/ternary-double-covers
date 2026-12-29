import Ternary.HoneyguideCredits

/-! One direction loses pair positions, the opposite end pays the imbalance. -/
namespace Ternary.Millbird
open Lower Chart
set_option maxHeartbeats 4660000
set_option maxRecDepth 4666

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
/-- The imbalance is paid on the direction opposite to a loss of pair positions. -/
theorem one_column (s t : Side) (v : isPair t<isPair s) :
    2*quad (both t s)≤quad (first t s) := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem half (v : StepOut b c) : 2*joined c b≤headcount c b := by
  induction d with
  | zero => exact False.elim v
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [StepOut] at v
    rcases v with v|v
    · exact shift t s c b (.inl (one_column s t v))
    exact shift t s c b (.inr (ih v))

theorem reverse_live (v : live b c) : live c b := by
  obtain ⟨p,h⟩ := v
  exact ⟨p,by simpa [inter,Nat.mul_comm] using h⟩

theorem dear (v : StepOut b c) : headcount b c≤uneven b c := by
  have t := half v
  rw [←reverse_join b c] at t
  have a := ends_eq b c
  unfold ends at a
  omega

theorem incomparable (u : StepOut b c) (v : StepOut c b) : ends b c≤2*uneven b c := by
  have p := half u
  rw [←reverse_join b c] at p
  have q := half v
  have := ends_eq b c
  unfold ends at *
  omega

end Ternary.Millbird
