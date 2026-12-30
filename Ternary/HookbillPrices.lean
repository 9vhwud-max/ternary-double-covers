import Ternary.BlackspurRegion

/-! Charging a fractional unit on the first mark. -/
namespace Ternary.Hookbill
open Lower Chart
set_option maxHeartbeats 6020000
set_option maxRecDepth 6026

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat
open Pinkwing
open Silveryeye
open Russetwing
open Bluebird
open Silvercap
open Blackspur
variable {p q : Nat} {r : Frame d k} {Z : List (Sheet d)}

def ask (p q : Nat) (V : List (List (Box d))) (w : Window d) :=
  p+q*total V (fun C => flag C w)

def offer (p : Nat) (V : List (List (Box d))) (M : List (Box d)) (w : Window d) :=
  p*funds V M w

theorem scalar (p : Nat) (g : Window d → Nat) :
    census 1 1 (fun w => p*g w)=p*census 1 1 g := by
  induction p with
  | zero => simp [census_const]
  | succ p ih =>
    simp only [Nat.succ_mul]
    rw [census_add,ih]

theorem ask_mass (p q : Nat) (V : List (List (Box d))) :
    census 1 1 (ask p q V)=2^d*(p*2^d+q*Greylag.groups V) := by
  unfold ask Greylag.groups
  rw [census_add,census_const,scalar,←Snowcap.commute V flag]
  simp only [flag_mass]
  have u : total V (fun C => 2^d*Greylag.live C)=2^d*total V Greylag.live :=
    total_scale _ _ _
  rw [u,show 1+3*1=2*2 by rfl,Nat.mul_pow]
  grind

theorem offer_mass (p : Nat) (V : List (List (Box d))) (M : List (Box d)) :
    census 1 1 (offer p V M)=2^d*(p*Greylag.size V M) := by
  unfold offer
  rw [scalar,funds_mass]
  grind

theorem price_iff (p q : Nat) (V : List (List (Box d))) (M : List (Box d)) :
    census 1 1 (ask p q V)≤census 1 1 (offer p V M) ↔
      p*2^d+q*Greylag.groups V≤p*Greylag.size V M := by
  rw [ask_mass,offer_mass]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _),Nat.mul_le_mul_left _⟩

end Ternary.Hookbill
