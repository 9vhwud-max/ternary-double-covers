import Ternary.PetrelCharge

/-! Two common five-dimensional inequalities and a stricter price on the eight-pair face. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}


theorem five (h : Double B) :
    36≤6*C B 0+4*C B 1+3*C B 2 ∧
    366≤37*C B 0+26*C B 1+20*C B 2+8*C B 3 := by
  have l : 36≤6*C B 0+price B ∧ 58≤11*C B 0+2*premium B := by
    by_cases a : C B 0≤5
    · have := child_price h a
      have g : weak B≤1 := by unfold weak; split <;> decide
      omega
    omega
  have t := Skylark.weight_scale h; unfold Skylark.low at t
  have := gap_eq h
  unfold price premium at l
  omega

theorem six (h : Double A) :
    648≤36*C A 0+32*C A 1+28*C A 2+18*C A 3 ∧
    6588≤222*C A 0+204*C A 1+184*C A 2+144*C A 3+64*C A 4 := by
  have p := lift_four (d:=5) (a:=6) (b:=4) (c:=3) (t:=0) (m:=36) h
    (fun B g => by have := (five g).1; omega)
  have q := lift_four (d:=5) (a:=37) (b:=26) (c:=20) (t:=8) (m:=366) h
    (fun _ g => (five g).2)
  omega

theorem at_eight (h : Double A) (a : C A 0=0) (b : C A 1=5) (c : C A 2=8) :
    19≤C A 3 ∧ 265≤9*C A 3+4*C A 4 := by
  obtain ⟨r,s,F⟩ := fork h a b (by omega)
  have := F.total
  have := rates h
  have := mod32 h
  omega

end Ternary.Petrel
