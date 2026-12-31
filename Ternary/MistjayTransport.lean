import Ternary.DawnjayTargets

/-! Carry a pending integer displacement through one test. -/
namespace Ternary.Mistjay
open Cycle Lift
set_option maxHeartbeats 7290000
set_option maxRecDepth 7296

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay
open Dawnjay

theorem extend_even (A : Book (d+1)) (r : Chart (d+1)) (P : Family (d+1))
    (e : Even A.2 r.2 (tails P))
    (o : Odd (A.1.test r.1).step A.2 r.2 (mark P)) : Even A r P := by
  obtain ⟨V,v,j⟩ := e
  obtain ⟨w,z,g⟩ := o
  refine ⟨foldIn (A.1.test r.1).z 1 V w,?_,?_⟩
  · rw [fold_mass _ _ _ z,Query.mass_ok,v,level,Int.natCast_mul]
    grind
  rintro ⟨s,b⟩ u
  rw [fold_value _ _ _ z,j b ⟨s,u⟩,g _ b ⟨s,rfl,u⟩]
  simp only [value,Int.natCast_mul,Query.split_hi,Query.split_lo]
  grind

theorem extend_odd (A : Book (d+1)) (r : Chart (d+1)) (P : Family (d+1))
    (e : Even A.2 r.2 (tails P))
    (v : Hue → Int) (R : Marked (d+1)) (sub : Under R P) (l : Links v A r R)
    (o : Odd v A.2 r.2 (forget R)) : Odd v A r R := by
  obtain ⟨V,_,j⟩ := e
  obtain ⟨w,z,g⟩ := o
  obtain ⟨Q,y,t⟩ := l 0
  refine ⟨pass (A.1.test r.1).z Q V w,pass_rows _ y V z,?_⟩
  rintro a ⟨s,b⟩ u
  have p := sub a _ u
  have f : dot (Q a) s=v a*(sign s*(A.1.test r.1).step (tag s)) :=
    t a s ⟨(s,b),u,rfl⟩
  rw [pass_value,f,g a b ⟨s,u⟩,j b ⟨s,p⟩]
  simp only [value,Int.natCast_mul,Query.split_hi,Query.split_lo]
  grind

theorem build (A : Book d) (r : Chart d) (P : Family d) (h : Local A r P) :
    Even A r P ∧ ∀ v R, Under R P → Links v A r R → Odd v A r R := by
  induction d with
  | zero => exact ⟨origin _ _ _,fun _ _ _ _ => idle _ _ _ _⟩
  | succ d ih =>
    obtain ⟨e,o⟩ := ih A.2 r.2 (tails P) (later h)
    have t : Under (mark P) (tails P) := by
      rintro a b ⟨s,_,m⟩
      exact ⟨s,m⟩
    refine ⟨extend_even A r P e (o _ _ t (first h)),?_⟩
    intro v R s l
    exact extend_odd A r P e v R s l (o _ _ (Nightsun.later s) (drop l))

end Ternary.Mistjay
