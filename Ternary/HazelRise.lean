import Ternary.HazelTwins

/-! A rank-preserving suspension of a repeated point into an isolated three-star. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

def atop (e : Side) (x : Box d) : Box (d+1) := (e,x)

theorem atop_one (v : Z) (x : Box d) : pairs (atop (.one v) x) = pairs x := rfl
theorem atop_pair (v : Z) (x : Box d) : pairs (atop (.omitOne v) x) = pairs x + 1 := rfl
theorem atop_axis (e : Side) (x : Box d) : axis (atop e x) 0 = e := rfl

def doublet (R : List (Box d)) : List (Box (d+1)) :=
  R.flatMap fun y => [(atop (.one 0) y),(atop (.omitOne 0) y)]

def rise (x : Box d) (R : List (Box d)) : List (Box (d+1)) :=
  (atop (.omitOne 0) x) :: (atop (.omitOne 1) x) :: (atop (.omitOne 2) x) :: doublet R

theorem doublet_sum (R : List (Box d)) (f : Box (d+1) → Nat) :
    total (doublet R) f =
      total R (fun y => f (atop (.one 0) y) + f (atop (.omitOne 0) y)) := by
  induction R with
  | nil => rfl
  | cons y R ih =>
    change total ((atop (.one 0) y)::(atop (.omitOne 0) y)::doublet R) f = _
    rw [total_cons,total_cons,ih,total_cons,Nat.add_assoc]

theorem rise_hits (x : Box d) (R : List (Box d)) (p : Point (d+1)) :
    tally (rise x R) p = 2*hit x p.2 + tally R p.2 := by
  change total (rise x R) (fun y => hit y p) = _
  rw [rise,total_cons,total_cons,total_cons,doublet_sum]
  have q : (fun y : Box d => hit (d := d+1) (atop (.one 0) y) p + hit (d := d+1) (atop (.omitOne 0) y) p) =
      fun y => hit y p.2 := by
    funext y
    simp only [atop,hit,Side.hit]
    split <;> simp
  rw [q]
  rcases three p.1 with e|e|e <;> simp [atop,hit,Side.hit,e,tally,total] <;> omega

theorem rise_zero (x : Box d) (R : List (Box d)) :
    C (rise x R) 0 = C R 0 := by
  simp [C,rise,doublet_sum,atop_one,atop_pair]
  rfl

theorem rise_next (x : Box d) (R : List (Box d)) (k : Nat) (hx : pairs x = 0) :
    C (rise x R) (k+1) = (if k=0 then 3 else 0) + C R (k+1) + C R k := by
  simp only [C,rise,total_cons,doublet_sum,atop_one,atop_pair,hx,Nat.add_right_cancel_iff,total_plus]
  by_cases e : k=0
  · subst k; simp; omega
  · simp [e,Ne.symm e]; rfl

theorem rise_X (x : Box d) (R : List (Box d)) (hx : pairs x = 0) (a : C R 0 = 0) :
    Xi (rise x R) 0 = 3 := by
  simp only [Xi,rise,total_cons,doublet_sum,atop_one,atop_pair,hx,atop_axis,isPair]
  unfold C at a
  simp
  change 1 + (1 + (1 + total R (fun y => (if pairs y = 1 then 0 else 0) + (if pairs y = 0 then 1 else 0)))) = 3
  have z : (fun y : Box d => (if pairs y = 1 then 0 else 0) + (if pairs y = 0 then 1 else 0)) =
      fun y => if pairs y = 0 then 1 else 0 := by
    funext y; split <;> omega
  rw [z,a]

theorem rise_Xij (x : Box d) (R : List (Box d)) (hx : pairs x = 0) (b : C R 1 = 0)
    (i : Fin (d+1)) : Xij (rise x R) 0 i = 0 := by
  unfold Xij
  split
  · rfl
  rw [rise,total_cons,total_cons,total_cons,doublet_sum]
  simp only [atop_one,atop_pair,hx,atop_axis,isPair,Nat.zero_mul,ite_self,Nat.zero_add,show (1:Nat) ≠ 2 by decide,ite_false]
  apply vanish; intro y hy
  have p := term hy (fun y => if pairs y = 1 then 1 else 0)
  unfold C at b
  have q : pairs y + 1 ≠ 2 := by split at p <;> omega
  simp [q]

end Ternary.Hazel
