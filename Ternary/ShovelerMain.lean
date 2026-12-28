import Ternary.ShovelerBonds

/-! Tricolour compatibility with a completely arbitrary coordinate. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
theorem prices {r : Nat} (e : Even A) (o : Fits r A) (h : Covers A M T) :
    Bonds A M T := by
  induction r generalizing d T with
  | zero => exact bonds e (fun b hb => pure_stair (o b hb)) h
  | succ r ih =>
    cases d with
    | zero => exact Dovekie.start e h
    | succ d =>
      by_cases z : branch none A=[]
      · exact back_roll (ih (rolled_even e) (fits_grow o.2 (grow_empty z)) (rolled_test h))
      have L : Letters A M T :=
        fun v => ih (take_even e _) (inherit_fit o _) (take_cover h v)
      have S : Residual A M :=
        ih (take_even e _) (inherit_fit o _) (restart e o.1 h)
      exact ⟨full_step L S,one_step L S,two_step L S,width_step L S z⟩

theorem trios (h : Mixed A M) (o : Fits d A) :
    2^(d+1)+live A≤A.length+M.length := by
  have p : Covers A M (fun _ => False) := fun y w _ => .inr (mixed_charge h _)
  exact (prices (even (mixed_even h)) o p).full (by simp [num,Greylag.four])

theorem sharp (h : Double A) (o : Fits d A) : 2^(d+1) < A.length := by
  have t : Mixed A [] := fun x => by rw [h x]; rfl
  have q := trios t o
  have z : 0<2^(d+1) := Nat.pow_pos (by decide)
  simp only [List.length_nil,live] at q
  split at q <;> omega

end Ternary.Shoveler
