import Ternary.BandbirdVolume

/-! The second bit on and off a marked shadow. -/
namespace Ternary.Hihi
open Lower Chart
set_option maxHeartbeats 5460000
set_option maxRecDepth 5466

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird

variable {r : Frame d k}

theorem even_trim (p : Shape r e) (h : Prescribed e A) (g : Even A) :
    Even (A.map (trim r)) := by
  obtain ⟨y,a⟩ := available e
  intro x
  have t := g (plug r y x)
  rw [face_sum p h,active_one a,Nat.one_mul] at t
  exact t

theorem bit_on (p : Shape r e) (h : Prescribed e A) (a : Shadow e w)
    (x : Window k) : bit A (plug r w x)=bit (A.map (trim r)) x := by
  unfold bit
  rw [face_sum p h,active_one a,Nat.one_mul]

theorem bit_off (h : Prescribed e A) (g : Even A) (a : ¬Shadow e w) :
    bit A w=0 := by
  obtain ⟨k,r,p⟩ := frame_of e
  obtain ⟨x,q⟩ := representative r w
  have f : fixedProduct e w%2=0 := Classical.byContradiction (fun z => a (odd_in z))
  have y := even_trim p h g x
  have b := face_sum p h w x
  rw [q] at b
  have s : fixedProduct e w = 2*(fixedProduct e w/2) := by omega
  have u : total (A.map (trim r)) (vol x)=2*(total (A.map (trim r)) (vol x)/2) := by omega
  unfold bit
  rw [b,s,u,show ∀ n m : Nat, 2*n*(2*m)=4*(n*m) from by
    intro n m;rw [show (4:Nat)=2*2 from rfl];ac_rfl]
  omega

end Ternary.Hihi
