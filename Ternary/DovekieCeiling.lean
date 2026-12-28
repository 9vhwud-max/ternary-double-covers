import Ternary.DovekiePrices

/-! The exceptional-set price for arbitrary probes. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}

variable (L : Letters B P T) (S : Residual B P)
include L S
theorem wide_step (e : Even B) (o : Ordered B) (h : Covers B P T) :
    2^(d+2)+width B ≤ B.length+P.length+2 := by
  by_cases z : branch none B=[]
  · exact wide_cost e (empty_star o z) h
  have liveStar : live (branch none B)=1 := by simp [live,z]
  have pay : 2^(d+1)+1 ≤ (branch none B).length+(branch none P).length+num (common B) := by
    by_cases a : num (common B)=0
    · have p := S.full a;omega
    by_cases b : num (common B)≤1
    · have p := S.one b;omega
    by_cases c : num (common B)≤2
    · have p := S.two c;omega
    have p := S.wide;omega
  have a := (L 0).wide
  have b := (L 1).wide
  have c := (L 2).wide
  have v := spread B
  have k := cut_cost B P
  simp only [Greylag.four,q] at k
  rw [Nat.pow_succ]
  omega

end Ternary.Dovekie
