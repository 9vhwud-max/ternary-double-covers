import Ternary.HookbillPrices

/-! A common price ratio across different faces. -/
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

def Rate (p q : Nat) (U : List (Box d) → Prop) : Prop :=
  ∀ (V : List (List (Box d))) (M : List (Box d)), Solid V →
    (∀ C∈V, U C) → (∀ x, 1≤points V M x) →
    p*2^d+q*Greylag.groups V≤p*Greylag.size V M

theorem rate_ready : Rate (d:=d) 1 1 Ready := by
  intro V M s a l
  have g : regular V := fun C b => ⟨s C b,a C b⟩
  simpa only [Nat.one_mul] using full_test (M:=M) g (fun w _ => l w)

theorem outside_rate (u : Templates Z V) (g : Solid V)
    (l : ∀ y, 1≤points V M y) (v : ∀ e∈Z, ¬Shadow e w) :
    ask p q V w≤offer p V M w := by
  have t := outside_buy u g l v
  have h := (outside_data u g v).2.2
  unfold demand at t
  simp only [ask,h,Nat.mul_zero,Nat.add_zero,offer] at t ⊢
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left p t

theorem collect_rate (a : Cascade Z)
    (l : Checks (ask p q V) (offer p V M) Z (fun _ => True)) :
    p*2^d+q*Greylag.groups V≤p*(V.flatten.length+M.length) := by
  rw [flatten_count]
  exact (price_iff _ _ _ _).mp (ordered_sum a l)

end Ternary.Hookbill
