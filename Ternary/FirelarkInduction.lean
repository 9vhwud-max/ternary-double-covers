import Ternary.NightsunTests

/-! Combine the two signed tests on a longer suffix. -/
namespace Ternary.Firelark
open Cycle Lift
set_option maxHeartbeats 6950000
set_option maxRecDepth 6956

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun

theorem extend_even (A r : Chart (d+1)) (P : Family (d+1))
    (h : Admissible A P) (e : EvenTest A.2 r.2 (tails P))
    (o : OddTest A.2 r.2 (track A.1 P)) : EvenTest A r P := by
  obtain ⟨V,v,j⟩ := e
  obtain ⟨w,z,g⟩ := o
  refine ⟨foldIn (middle A.1 r.1) (switch A.1 r.1) V w,?_,?_⟩
  · rw [fold_mass _ _ _ z,middle_mass,v,scale,Int.natCast_mul]
    grind
  rintro ⟨s,b⟩ u
  have f := side_values _ r.1 s (h.1 s b u)
  have t : switch A.1 r.1*sign s*act (w (tag s)) b =
      switch A.1 r.1*sign s*((product up A.2 r.2 b : Int)-product down A.2 r.2 b) := by
    by_cases a : A.1=none
    · rw [g _ _ ⟨a,s,rfl,u⟩]
    have k : switch A.1 r.1=0 := by
      cases p : A.1 with
      | none => exact (a p).elim
      | some m => rfl
    rw [k,Int.zero_mul,Int.zero_mul,Int.zero_mul]
  rw [fold_value _ _ _ z,j b ⟨s,u⟩,t]
  simp only [product,Int.natCast_mul,f.1,f.2]
  grind

theorem extend_odd (A r : Chart (d+1)) (P : Family (d+1))
    (h : Admissible A P) (e : EvenTest A.2 r.2 (tails P))
    (R : Marked (d+1)) (sub : Under R P) (l : Links A R)
    (o : OddTest A.2 r.2 (forget R)) : OddTest A r R := by
  obtain ⟨V,_,j⟩ := e
  obtain ⟨w,z,g⟩ := o
  obtain ⟨Q,y,t⟩ := choose A.1 r.1 R l.1
  refine ⟨pass (middle A.1 r.1) Q V w,pass_rows _ y V z,?_⟩
  rintro i ⟨s,b⟩ u
  have a := sub i _ u
  have f := side_values _ r.1 s (h.1 s b a)
  rw [pass_value,t i s b u,g i b ⟨s,u⟩,j b ⟨s,a⟩]
  simp only [product,Int.natCast_mul,f.1,f.2]
  grind

end Ternary.Firelark
