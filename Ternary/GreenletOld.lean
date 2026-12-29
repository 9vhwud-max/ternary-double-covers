import Ternary.GreenletFee

/-! The previous pricing rule dominates the half-price rule. -/
namespace Ternary.Greenlet
open Lower Chart
set_option maxHeartbeats 4030000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem cap (L : List (Box d)) (x : Window d) (a b : Box d) : fee L x a b≤2 := by
  unfold fee
  split
  · split
    · split <;> decide
    decide
  decide

theorem waived (s : Safe L a b x) (t : ¬Clash L x a b) : fee L x a b=0 := by
  simp [fee,s,t]

theorem half (s : Safe L a b x) (t : Ready L a b x) : fee L x a b≤1 := by
  unfold fee
  rw [ite_eq_left s,ite_eq_left t]
  split <;> decide

theorem free_edge (h : CometCore.Twice L) (u : a∈L) (v : b∈L) (c : ¬Charge L a b x) :
    fee L x a b=0 := by
  apply waived
  · rintro p ⟨y,i,n,z⟩
    exact reached h u v ⟨c,y,i,⟨z.2.2.2.2.2.2.1.1,n⟩,z⟩
  rintro ⟨p,r,⟨y,i,n,z⟩,⟨w,j,l,t⟩,e⟩
  have m := near_mark i z.2.2.2.2.2.2.1.1
  rcases free c m with g|g
  · obtain ⟨a,b⟩ := link h g u v m
    exact e ((agree_near b i z).trans (agree_near b j t).symm)
  exact g.2 ⟨p,r,⟨y,i,n,z⟩,⟨w,j,l,t⟩,e⟩

theorem dominated (h : CometCore.Twice L) (u : a∈L) (v : b∈L) (x : Window d) :
    fee L x a b ≤ 2*Berrypecker.paid L x a b := by
  by_cases m : Charge L a b x
  · simpa [Berrypecker.paid,ind,m] using cap L x a b
  rw [free_edge h u v m]
  exact Nat.zero_le _

end Ternary.Greenlet
