import Ternary.GodwitCharge

/-! An active projection is visible on at least two letters. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def ink (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) :=
  sum3 (fun x => area L (tap F i x) j k)

theorem ink_flip (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) :
    ink L F i j k=ink L F i k j := by
  unfold ink
  simp only [area_flip L _ j k]

theorem ink_expr (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) :
    ink L F i j k = sum3 (fun x => sum3 (fun y => sum3
     (fun z => cells L F i j k x y z % 2))) := rfl

theorem ink_swap (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d) :
    ink L F i j k=ink L F j i k := by
  rw [ink_expr,ink_expr]
  simp only [sum3,cells12 L F i j]
  omega

theorem cell_face (L : List (Box d)) (f : Thick F l) (i j : Fin d) (v w : Z) :
    sum3 (fun x => face L (tap F l x) i j v w) = 2 * face L F i j v w := by
  let g := fun b => F b * touch b i v * touch b j w
  have q : Thick g l := fun b h => f b (by intro t; simp [g,t] at h)
  have s (x) : face L (tap F l x) i j v w=freqAt L g l x := by
    apply same; intro b _
    dsimp only [tap,g]
    rw [Nat.mul_right_comm (F b) (touch b l x), Nat.mul_right_comm _ (touch b l x)]
  simp only [s]; exact mass_at L g l 1 q

theorem two_lit (L : List (Box d)) (f : Thick F l) (i j : Fin d) :
    2*on (ink L F l i j) ≤ sum3 (fun x => on (area L (tap F l x) i j)) := by
  have g {x y z : Z} (a : y≠x) (b : z≠x) (c : y≠z) :
      area L (tap F l x) i j ≤ area L (tap F l y) i j+
        area L (tap F l z) i j+area L (tap F l z) i j := by
    apply dominant
    intro v w
    have h := cell_face L f i j v w
    rw [perm3 _ a b c] at h; omega
  have s0 := g (x:=0) (y:=1) (z:=2) (by decide) (by decide) (by decide)
  have s1 := g (x:=1) (y:=0) (z:=2) (by decide) (by decide) (by decide)
  have s2 := g (x:=2) (y:=0) (z:=1) (by decide) (by decide) (by decide)
  have z (x y u : Nat) (p : x≤y+u+u) (q : y≤x+u+u) (r : u≤x+y+y) :
      2*on (x+y+u)≤on x+on y+on u := by
    unfold on
    split <;> split <;> split <;> split <;> omega
  exact z _ _ _ s0 s1 s2

end Ternary.Godwit
