import Ternary.RailFactor

/-! Separating the old three ranks from the two new ones. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def low3 (i j k : Fin d) (b : Box d) := if pairs b≤2 then planar i j k b else 0
def low4 (i j k l : Fin d) (b : Box d) := if pairs b≤2 then planar4 i j k l b else 0
def arm (i j k l : Fin d) (b : Box d) := if pairs b≤2 then strand i j k l b else 0
def late (i j k l : Fin d) (b : Box d) := if pairs b≤2 then 0 else strand i j k l b
def top (i j k l : Fin d) (b : Box d) :=
  if pairs b=4 ∧ wide b i=1 ∧ wide b j=1 ∧ wide b k=1 ∧ wide b l=1 then 1 else 0

structure Early (L : List (Box d)) : Prop where
  lower : ∀ {i j k}, Distinct i j k → ∀ v w u, cells L (low3 i j k) i j k v w u%2=0
  upper : ∀ {i j k l}, Four i j k l → ∀ v w u x, hit4 L (low4 i j k l) i j k l v w u x%2=0

theorem four_wide (a : Four i j k l) (b : Box d) :
    width i j k b + wide b l ≤ pairs b := by
  let f (x : Fin d) := if x=i then 0 else wide b x
  have r := sum_three_le f a.jk a.jl a.kl
  have s : sumI f + wide b i=pairs b := by
    rw [← sumI_pairs]; exact without (wide b) i
  have q : wide b j+wide b k+wide b l ≤ sumI f := by
    simpa only [f,ite_eq_right a.ij.symm,ite_eq_right a.ik.symm,ite_eq_right a.il.symm] using r
  unfold width; omega

theorem split_four (a : Four i j k l) (b : Box d) :
    low4 i j k l b = low3 i j k b + arm i j k l b := by
  have := four_wide a b
  unfold low4 low3 arm strand planar4 planar residual
  rcases wide_bit b l with t|t <;> rw [t] <;> grind

theorem cell_add (L : List (Box d)) (F G : Box d → Nat) (i j k : Fin d) (v w u : Z) :
    cells L (fun b => F b+G b) i j k v w u =
      cells L F i j k v w u + cells L G i j k v w u := by
  simp only [cells,face,tap,Nat.add_mul,total_plus]

theorem tap_add (L : List (Box d)) (F G : Box d → Nat) (i j k l : Fin d) (v w u x : Z) :
    hit4 L (fun b => F b+G b) i j k l v w u x =
      hit4 L F i j k l v w u x + hit4 L G i j k l v w u x := by
  simp only [hit4,cells,face,tap,Nat.add_mul,total_plus]

theorem hit4_sum (L : List (Box d)) {r : Nat} (f : ∀ b, F b≠0 → wide b l=r)
    (i j k : Fin d) (v w u : Z) :
    sum3 (hit4 L F i j k l v w u) = (1+r)*cells L F i j k v w u := by
  let g := fun b => F b*touch b i v*touch b j w*touch b k u
  have e : ∀ b, g b≠0 → wide b l=r := fun b p => f b (by intro t; simp [g,t] at p)
  have s : hit4 L F i j k l v w u = freqAt L g l := by
    funext x; apply same; intro b _
    dsimp only [tap,g]
    rw [Nat.mul_right_comm (F b) (touch b l x),Nat.mul_right_comm _ (touch b l x),
        Nat.mul_right_comm _ (touch b l x)]
  rw [s]; exact mass_at L g l r e

theorem no_outside (a : Four i j k l) : Narrow (low3 i j k) l := by
  intro b h; have := four_wide a b
  unfold low3 planar at h; grind

theorem exterior (i j k l : Fin d) : Thick (arm i j k l) l := by
  intro b h; rcases wide_bit b l with y|y
  · simp [arm,strand,y] at h
  · exact y

end Ternary.Rail
