import Ternary.CrestedlarkDrain

/-! Use any network cut instead of the entire shared-side surcharge. -/
namespace Ternary.Crestedlark
open Lower Chart
set_option maxHeartbeats 4190000
set_option maxRecDepth 4196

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

theorem add (L : List (Box d)) (f g : Box d → Box d → Nat) :
    duos L (fun b c => f b c+g b c)=duos L f+duos L g := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [duos,duos,duos,total_plus,ih];omega

noncomputable def bill (L : List (Box d)) (r : Layout d) := duos L (cutBill r)

theorem exact_cost (h : Double L) (r : Layout d) :
    12*4^d ≤ 6*(2^d*L.length)+2*duos L entropy+bill L r := by
  have a := static_bound h r
  have e : tariff r=fun b c => 2*entropy b c+cutBill r b c :=
    funext fun b => funext (fixed_base r b)
  rw [e,add,Mangotree.scale] at a
  unfold bill
  omega

theorem cut_bound (h : Double L) (r : Layout d) :
    12*4^d≤2^d*(8*L.length+CometInd.edges L)+bill L r := by
  have s := tangent_sum h
  have u := exact_cost h r
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 8]
  omega

theorem confirm (h : Double L) (r : Layout d)
    (q : 2^d*CometInd.edges L+bill L r≤4*(2^d*L.length)) : 2^d≤L.length := by
  have a := cut_bound h r
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 8] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  omega

end Ternary.Crestedlark
