import Ternary.BeardedreedlingPrice

/-! Keep every split disagreement above a freely chosen integral threshold. -/
namespace Ternary.Smew
open Lower Chart
set_option maxHeartbeats 4340000
set_option maxRecDepth 4346

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
open Owlfinch
open Seagull
open Beardedreedling
def extra (k : Nat) (b : Box d) (x : Window d) (c a : Box d) :=
  (Owlfinch.distance [] b c a-k)*Owlfinch.together x b c a

def cross (k : Nat) (b : Box d) (A : List (Box d)) :=
  duos A (surcharge k b)

theorem truncate (k : Nat) (b : Box d) (x : Window d) (A : List (Box d)) :
    duos A (fun c a => Owlfinch.distance [] b c a*Owlfinch.together x b c a) ≤
      k*duos A (Owlfinch.together x b)+duos A (extra k b x) := by
  rw [←Mangotree.scale,←Crestedlark.add]
  apply Pinkfoot.duo_le
  intro c _ a _
  unfold extra
  have t := Nat.mul_le_mul_right (Owlfinch.together x b c a)
    (show Owlfinch.distance [] b c a≤k+(Owlfinch.distance [] b c a-k) by omega)
  rwa [Nat.add_mul] at t

theorem clearDen (p q k z : Nat) (h : 1≤k) (a : k*p≤k*q+z) : p≤q+z := by
  apply Nat.le_of_mul_le_mul_left _ h
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_right z h
  omega

theorem even_case (u : Waterthrush.bit b A x=0) (k : Nat) :
    2*polarity A b x ≤ k*marks b A x+2*duos A (extra k b x) := by
  have e : Silverwing.score [] b A x=polarity A b x := by
    have s : fresh [] b A x=fun i => localBit A b x i := by funext i;simp [fresh]
    rw [Silverwing.score,s,polarity]
  by_cases z : marks b A x=0
  · rw [←e,zero_score z,Nat.mul_zero]
    exact Nat.zero_le _
  have q : 1≤marks b A x-1 := by unfold Waterthrush.bit at u;omega
  have t := Nat.mul_le_mul_left 2 (Nat.le_trans (hamming u []) (truncate k b x A))
  rw [Nat.mul_add,Nat.mul_left_comm 2 k,pair_count,e] at t
  apply clearDen _ _ _ _ q
  rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ k]
  exact t

end Ternary.Smew
