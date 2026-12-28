import Ternary.NunbirdLevels

/-! The two-position table has only two independent entries. -/
namespace Ternary.Nunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}
theorem rank_two {r : Pattern 3} (h : fits P r) (p : Twice P) (v : width r=2) :
    zeroes (bit P)=0 ∧ twos (bit P)=ones (bit P)+threes (bit P) ∧
    threes (bit P)=2*P.length ∧ P.length≤4 := by
  have t := point_total h p
  rw [v] at t
  have e : threes (bit P)=2*P.length := by omega
  suffices zeroes (bit P)=0 ∧ twos (bit P)=ones (bit P)+threes (bit P) ∧
      threes (bit P)≤9 by omega
  have j (z : Pattern 3) : sumAt z (bit P) ≤ sizeAt z := by
    have b := sum_mono z (f:=bit P) (g:=fun _ => 1) (fun w => by unfold bit;omega)
    rwa [sum_unit,Nat.mul_one] at b
  obtain ⟨x,y,z,⟨⟩⟩ := r
  have u : ((x,y,z,()) : Pattern 3)=t4 ∨ ((x,y,z,()) : Pattern 3)=t5 ∨
      ((x,y,z,()) : Pattern 3)=t6 := by
    cases x <;> cases y <;> cases z <;> simp [width,t4,t5,t6] at v ⊢
  unfold zeroes ones twos threes
  rcases u with u|u|u <;> rw [u] at h
  · have x : sumAt t4 (bit P)=sumAt t7 (bit P) :=
      invariant h (by simp [agree,t4,t7]) high rfl
    have y : sumAt t5 (bit P)=sumAt t3 (bit P) :=
      invariant h (by simp [agree,t4,t5,t3]) high rfl
    have z : sumAt t6 (bit P)=sumAt t2 (bit P) :=
      invariant h (by simp [agree,t4,t6,t2]) high rfl
    have g := two_zero h (z:=t0) (by decide)
    have l := two_zero h (z:=t1) (by decide)
    have : sumAt t4 (bit P)≤9 := j t4
    omega
  · have x : sumAt t5 (bit P)=sumAt t7 (bit P) :=
      invariant h (by simp [agree,t5,t7]) high rfl
    have y : sumAt t6 (bit P)=sumAt t1 (bit P) :=
      invariant h (by simp [agree,t5,t6,t1]) high rfl
    have z : sumAt t4 (bit P)=sumAt t3 (bit P) :=
      invariant h (by simp [agree,t5,t4,t3]) high rfl
    have g := two_zero h (z:=t0) (by decide)
    have l := two_zero h (z:=t2) (by decide)
    have : sumAt t5 (bit P)≤9 := j t5
    omega
  · have x : sumAt t6 (bit P)=sumAt t7 (bit P) :=
      invariant h (by simp [agree,t6,t7]) high rfl
    have y : sumAt t4 (bit P)=sumAt t2 (bit P) :=
      invariant h (by simp [agree,t6,t4,t2]) high rfl
    have z : sumAt t5 (bit P)=sumAt t1 (bit P) :=
      invariant h (by simp [agree,t6,t5,t1]) high rfl
    have g := two_zero h (z:=t0) (by decide)
    have l := two_zero h (z:=t3) (by decide)
    have : sumAt t6 (bit P)≤9 := j t6
    omega

end Ternary.Nunbird
