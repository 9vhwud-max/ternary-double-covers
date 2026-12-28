import Ternary.RockjumperPass

/-! An ordered test looking only at actual sources. -/
namespace Ternary.Rockjumper
open Lower Chart
set_option maxHeartbeats 2640000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
open Shoveler
variable {r : Nat} {u : Cut} {C Q : List (Box (d+3))}
theorem shift (l : r≤d) (o : Shield (r+1) B P) (z : branch none B=[]) :
    Shield r (rolled B) (rolled P) := by
  apply shield_tip l
  intro u
  refine ⟨_,_,push_roll B u ?_,push_roll P u (fun _ _ => trivial),o.2 u⟩
  intro b hb
  exact Tattler.pair_first z (swap b) (List.mem_map.mpr ⟨b,hb,rfl⟩)

theorem prices (l : r≤d) (e : Even A) (o : Shield r A M) (h : Covers A M T) :
    Bonds A M T := by
  induction r generalizing d T with
  | zero => exact bonds e (fun b hb => pure_stair (o b hb)) h
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      have g : r≤d := by omega
      by_cases z : branch none A=[]
      · exact back_roll (ih (Nat.le.step g) (rolled_even e) (shift g o z) (rolled_test h))
      have L : Letters A M T :=
        fun v => ih g (take_even e _) (o.2 _) (take_cover h v)
      have S : Residual A M :=
        ih g (take_even e _) (o.2 _) (guard_step o.1 h)
      exact ⟨full_step L S,one_step L S,two_step L S,width_step L S z⟩

theorem guarded (h : Mixed A M) (o : Shield d A M) :
    2^(d+1)+live A≤A.length+M.length := by
  have p : Covers A M (fun _ => False) := fun y w _ => .inr (mixed_charge h _)
  exact (prices (Nat.le_refl _) (even (mixed_even h)) o p).full (by simp [num,Greylag.four])

theorem strict (h : Double A) (o : Shield d A []) : 2^(d+1) < A.length := by
  have t : Mixed A [] := fun x => by rw [h x]; rfl
  have q := guarded t o
  have z : 0<2^(d+1) := Nat.pow_pos (by decide)
  simp only [List.length_nil,live] at q
  split at q <;> omega

end Ternary.Rockjumper
