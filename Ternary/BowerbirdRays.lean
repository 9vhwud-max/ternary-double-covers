import Ternary.BowerbirdFans

/-! A pulse counts only when the same source has another destination. -/
namespace Ternary.Bowerbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

theorem moved_fan (R : Order d) (C : List (Box d)) (i : Fin d) :
    Fan (C.map (reorder R.read)) i ↔ Fan C (R.read i) := by
  constructor
  · rintro ⟨j,k,e,q,t⟩
    rw [order_arc] at q t
    exact ⟨_,_,fun z => e (by simpa only [R.right] using congrArg R.back z),q,t⟩
  rintro ⟨j,k,e,q,t⟩
  refine ⟨R.back j,R.back k,fun z => e (by simpa only [R.left] using congrArg R.read z),?_,?_⟩
  · rw [order_arc,R.left];exact q
  rw [order_arc,R.left];exact t

theorem moved_ray (R : Order d) (C : List (Box d)) (i j : Fin d) :
    ray (C.map (reorder R.read)) i j=ray C (R.read i) (R.read j) := by
  simp only [ray,moved_fan,order_arc]

theorem moved_reach (R : Order d) (V : List (List (Box d))) (i j : Fin d) :
    reach (orderGroups R V) i j=reach V (R.read i) (R.read j) := by
  simp [reach,orderGroups,total,Function.comp_def,moved_ray]

theorem effective {D : List (Box (d+2))} (h : Panel D) (p : Twice D) :
    pulse (cut (bit D) none)≤ray D 0 (0 : Fin (d+1)).succ := by
  by_cases e : pulse (cut (bit D) none)=1
  · have t : fires (bit D) 1 := by rw [fires];exact ⟨none,by rw [fires];exact e⟩
    obtain ⟨i,j,k,f,g,w,a,b⟩ := locate h p t
    have l : i=0 := Fin.ext (show i.val=0 by omega)
    have y : j=(0 : Fin (d+1)).succ := Fin.ext (by exact g)
    have n : j≠k := fun u => Nat.ne_of_lt w (g.symm.trans (congrArg Fin.val u))
    rw [l] at a b
    have r : Fan D 0 := ⟨j,k,n,a,b⟩
    rw [y] at a
    rw [ray,ite_eq_left (show Fan D 0 ∧ broad D 0 (0 : Fin (d+1)).succ from ⟨r,a⟩),e]
    exact Nat.le_refl _
  unfold pulse at e ⊢;omega

end Ternary.Bowerbird
