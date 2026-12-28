import Ternary.RosefinchHigh

/-! Every mask contributes to just one coefficient. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem direction (s t : Side) (p : Int) :
    pick s (fun u => ↑(shows u t)*p)=
    if zed s=zed t then 2*p else 0 := by
  cases s <;> cases t <;> rename_i x y <;>
    rcases show x=0 ∨ x=1 ∨ x=2 by omega with rfl|rfl|rfl <;>
    rcases show y=0 ∨ y=1 ∨ y=2 by omega with rfl|rfl|rfl <;>
    simp [pick,shows,overlap,zed,Side.hit] <;> omega

theorem peel (t : Box (j+1)) (u : Cut) (w : Window j) :
    mark (d:=j+1) (u,w) t=shows u t.1*mark w t.2 := by
  change overlap u t.1 * vol w t.2 % 2 = (overlap u t.1%2)*(vol w t.2%2)
  rw [Nat.mul_mod]
  exact Nat.mod_eq_of_lt (by
    have := Nat.mul_le_mul (show overlap u t.1%2 ≤ 1 by omega) (show vol w t.2%2 ≤ 1 by omega)
    omega)

theorem mask_step (r t : Box (j+1)) :
    coeff r (fun x => mark x t)=
      if zed r.1=zed t.1 then 2*coeff r.2 (fun x => mark x t.2) else 0 := by
  rw [coeff,←direction]
  apply congrArg (pick r.1)
  funext u
  rcases show shows u t.1=0 ∨ shows u t.1=1 by unfold shows;omega with m|m <;>
    simp [peel,m,coeff_zero]

theorem mask (b c : Box j) : coeff b (fun x => mark x c) =
    if Same b c then ↑(2^j : Nat) else 0 := by
  induction j with
  | zero =>
    rw [ite_eq_left (show Same b c from fun i => Fin.elim0 i)]
    rfl
  | succ j ih =>
    have e : Same b c ↔ zed b.1=zed c.1 ∧ Same b.2 c.2 := by
      constructor
      · exact fun h => ⟨h 0,fun i => h i.succ⟩
      rintro ⟨a,g⟩ i
      cases i using Fin.cases with
      | zero => exact a
      | succ k => exact g k
    rw [mask_step,ih,Nat.pow_succ]
    by_cases a : zed b.1=zed c.1
    · simp only [e,a,ite_true,true_and]
      split <;> omega
    simp [e,a]

end Ternary.Rosefinch
