import Ternary.GrebeOrbit

/-! Two opposite readings of a single unmarked edge. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
namespace Check
open Flag (evaluate allThree sum_three add_tr)
variable (b : Box d) (L : List (Box d))
def atFlip (c : Window d) (i j : Fin d) := good L (flip b c i) j

def same (c : Window d) (i j k : Fin d) :=
  aligned (good L c i) (good L c j) (good L c k) (atFlip b L c i j) (atFlip b L c i k)
def diff (c : Window d) (i j k : Fin d) :=
  opposed (good L c i) (good L c j) (good L c k) (atFlip b L c i j) (atFlip b L c i k)

def returnPower (c : Window d) := ps b (fun i => rise L b (flip b c i) i)

theorem diffs (c : Window d) :
    tr b (allThree (same b L c)) = tr b (allThree (diff b L c)) +
      3*(power L b c + returnPower b L c) := by
  rw [sum_three,sum_three,← Nat.mul_add]
  apply congrArg (3 * ·)
  unfold tr power returnPower
  rw [← ps_plus,← ps_plus]
  apply congrArg (ps b)
  funext i
  have hd (x y : Nat) : x*x+y*y = x*y+y*x+((y-x)^2+(x-y)^2) := by
    rcases Nat.le_total x y with h|h
    · rw [Nat.sub_eq_zero_of_le h]
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      grind
    · rw [Nat.sub_eq_zero_of_le h]
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      grind
  simp only [same,diff,aligned,opposed,atFlip,rise,good_flip,flip_back,rate,
    ps_plus,ps_left,ps_right]
  have := congrArg ((1-good L c i)*·)
    (hd (ps b (good L c)) (ps b (good L (flip b c i))))
  grind

theorem both_sides (P Q : Nat) :
    walk P Q b (returnPower b L) = walk P Q b (power L b) := by
  unfold returnPower power
  rw [walk_ps,walk_ps]
  apply congrArg (ps b)
  funext i
  exact walk_flip P Q b i (fun c => rise L b c i)

end Check

end Ternary.Grebe
