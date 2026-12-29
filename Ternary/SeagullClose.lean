import Ternary.SeagullLocal

/-! Directed entropy is at most one half per end. Small support diameter pays no surcharge. -/
namespace Ternary.Seagull
open Lower Chart
set_option maxHeartbeats 4320000
set_option maxRecDepth 4326

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
open Owlfinch
theorem twice (r : Nat) : 2*r≤2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos r
    omega

theorem point_cap (b c : Box d) : 2*entropyAt b c≤2^d*adj b c := by
  have t := Nat.mul_le_mul_right (headcount b c) (twice (Saltator.depth b c))
  rwa [Nat.mul_assoc,incident_eq] at t

theorem half_cap (b : Box d) (A : List (Box d)) : 2*localEntropy b A≤2^d*width b A := by
  unfold localEntropy width
  rw [←total_scale,←total_scale]
  exact total_le A _ _ (fun c _ => point_cap b c)

def Close (b : Box d) (A : List (Box d)) :=
  ∀ c∈A, ∀ a∈A, live b c → live b a → distance [] b c a≤2

theorem free_pair (z : Close b A) (u : c∈A) (v : a∈A) :
    triple [] b c a=0 := by
  have f (x : Window d) : Owlfinch.toll [] b x c a=0 := by
    by_cases w : live b c
    · by_cases s : live b a
      · simp [Owlfinch.toll,Nat.sub_eq_zero_of_le (z c u a v w s)]
      simp [Owlfinch.toll,Owlfinch.together,vanished s]
    simp [Owlfinch.toll,Owlfinch.together,vanished w]
  simp [triple,f,census_const]

theorem near_cap (h : Double L) (w : L.Perm (b::A)) (z : Close b A) :
    2*costOf b A ≤ 2^d*width b A := by
  have e := local_cost h w
  rw [Sittella.pairs_eq (fun _ u _ v => free_pair z u v)] at e
  have t (C : List (Box d)) : duos C (fun _ _ => 0)=0 := by
    induction C with
    | nil => rfl
    | cons c C ih => simp only [duos,total_const,Nat.zero_mul,ih,Nat.zero_add]
  rw [t] at e
  have := half_cap b A
  omega

end Ternary.Seagull
