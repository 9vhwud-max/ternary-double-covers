import Ternary.MoonlarkStep

/-! A nonnegative head split with disjoint coefficients. -/
namespace Ternary.Icewing
open Cycle Lift
set_option maxHeartbeats 6840000
set_option maxRecDepth 6846

open Rustywing Amberwing Sandwing Windhover Moonlark
variable {d k : Nat} {x y : Pt} {g : Table}

theorem track_diag (v : Tracks (d+1) g) : Tracks d (diag g) := by
  intro a x y m n q
  exact v a (a::x) (a::y) (by simp [m]) (by simp [n])
    (congrArg (List.cons (paintSide a a)) q)

theorem track_off (v : Tracks (d+1) g) : Tracks d (off g) := by
  intro a x y m n q
  exact v a (other a::x) (other a::y) (by simp [m]) (by simp [n])
    (congrArg (List.cons (paintSide a (other a))) q)

def Extends (d : Nat) (g r : Table) (u v : Nat) :=
  ∀ x : Pt, x.length=d → ∀ a i : Hue,
    g a (i::x)= r a x + if i=a then u else v

theorem split_head (z : Layer (d+1) k g) :
    ∃ (r : Table) (u v : Nat),
      Tracks d r ∧ (u=0 ∨ v=0) ∧ Extends d g r u v := by
  let x0 : Pt := List.replicate d 0
  let a0 := diag g 0 x0
  let b0 := off g 0 x0
  have h (x : Pt) (p : x.length=d) (a : Hue) :
      (diag g a x : Int) - off g a x = (a0 : Int) - b0 :=
    uniform_step z p a
  by_cases m : b0≤a0
  · refine ⟨off g,a0-b0,0,track_off z.track,Or.inr rfl,?_⟩
    intro x p a i
    have f := h x p a
    rw [head_value z.track p]
    split <;> omega
  refine ⟨diag g,0,b0-a0,track_diag z.track,Or.inl rfl,?_⟩
  intro x p a i
  have f := h x p a
  rw [head_value z.track p]
  split <;> omega

end Ternary.Icewing
