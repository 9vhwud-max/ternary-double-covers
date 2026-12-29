import Ternary.YellowfrontSeven

/-! Two pointwise congruent box pairs cannot both have a double hit under separation. -/
namespace Ternary.Oriolefinch
open Lower Chart
set_option maxHeartbeats 4880000
set_option maxRecDepth 4886

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront

theorem vanished (p : Form i l m s a t b) (e : SumSide s t u) (j : SumBox a b c)
    (x : Point (d+1)) (h : tally [l,m] x=2)
    (w : Form i n r s c u b ∨ Form i n r t c u a) : tally [n,r] x=0 := by
  obtain ⟨q,v,rfl⟩ := peel i x
  rw [p.mass] at h
  have y : s.hit v=1 ∧ t.hit v=1 ∧ hit a q=1 ∧ hit b q=1 := by
    have := hit_small a q
    have := hit_small b q
    rcases side_bit s v with m|m <;> rcases side_bit t v with n|n <;>
      rw [m,n] at h <;> omega
  have z : u.hit v=0 := by rw [←e,y.1,y.2.1]
  have d : hit c q=0 := by rw [←j,y.2.2.1,y.2.2.2]
  rcases w with t|t <;> rw [t.mass,d,z,Nat.mul_zero,Nat.zero_mul]

theorem no_four (z : Solid [a,b]) (w : Separate [a,b] [c,f])
    (h : ∀ p, tally [a,b] p%2=tally [c,f] p%2)
    (x : Point d) (e : tally [a,b] x=2) : tally [c,f] x=0 := by
  have u : live a b := by
    refine ⟨x,?_⟩
    change hit a x*hit b x≠0
    change hit a x+(hit b x+0)=2 at e
    have m := hit_small a x
    have n := hit_small b x
    rw [show hit a x=1 by omega,show hit b x=1 by omega]
    decide
  cases d with
  | zero => exact False.elim (z.different (.refl _) (by intro;rfl))
  | succ d =>
    obtain ⟨i,p,q⟩ := pivot z u
    have s : Form i a b (axis a i) (shrink a i) (axis b i) (shrink b i) :=
      .inl ⟨at_slot a i,at_slot b i⟩
    obtain ⟨_,_,v,j,t⟩ := replace_pair h w s p q
    exact vanished s v j x e t

end Ternary.Oriolefinch
