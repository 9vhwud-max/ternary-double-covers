import Ternary.FirejayQuery

/-! Integer products for a full list of coordinate tests. -/
namespace Ternary.Firejay
open Cycle Lift
set_option maxHeartbeats 7270000
set_option maxRecDepth 7276

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}

def level : {n : Nat} → Book n → Chart n → Nat
  | 0,_,_ => 1
  | _+1,A,r => (A.1.test r.1).size*level A.2 r.2

def quiet : {n : Nat} → Book n → Chart n → Nat
  | 0,_,_ => 1
  | _+1,A,r => bonus r.1 (A.1.test r.1)*quiet A.2 r.2

def value (p : Query → Side → Nat) : {n : Nat} → Book n → Chart n → Box n → Nat
  | 0,_,_,_ => 1
  | _+1,A,r,b => p (A.1.test r.1) b.1*value p A.2 r.2 b.2

def anchor : {n : Nat} → Book n → Chart n → Point n
  | 0,_,_ => ()
  | _+1,A,r => ((A.1.test r.1).point,anchor A.2 r.2)

theorem high (A : Book d) (r : Chart d) (b : Box d) (h : 0<level A r)
    (t : 0<hit b (anchor A r)) : 0<value Query.hi A r b := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    change 0<s.hit (A.1.test r.1).point*hit b (anchor A.2 r.2) at t
    rw [level] at h
    exact Nat.mul_pos ((A.1.test r.1).positive s (Nat.pos_of_mul_pos_right h)
      (Nat.pos_of_mul_pos_right t)) (ih A.2 r.2 b (Nat.pos_of_mul_pos_left h)
      (Nat.pos_of_mul_pos_left t))

theorem low (A : Book d) (r : Chart d) (b : Box d) :
    level A r ∣ value Query.lo A r b := by
  induction d with
  | zero => exact Nat.dvd_refl 1
  | succ d ih =>
    exact Nat.mul_dvd_mul ((A.1.test r.1).multiple b.1) (ih A.2 r.2 b.2)

end Ternary.Firejay
