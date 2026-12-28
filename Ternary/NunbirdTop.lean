import Ternary.NunbirdPlane

/-! The all-pair table has at most six entries in its generating list. -/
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

theorem rank_three {r : Pattern 3} (h : fits P r) (p : Twice P) (v : width r=3) :
    zeroes (bit P)=0 ∧ ones (bit P)=0 ∧
    threes (bit P)=4*P.length ∧ P.length≤6 := by
  have t := point_total h p
  rw [v] at t
  have m := point_cap P
  have x : r=t7 := by
    obtain ⟨x,y,z,⟨⟩⟩ := r
    cases x <;> cases y <;> cases z <;> simp [width,t7] at v ⊢ <;> rfl
  subst r
  refine ⟨two_zero h (z:=t0) (by decide),?_,by omega,by omega⟩
  unfold ones
  rw [two_zero h (z:=t1) (by decide),two_zero h (z:=t2) (by decide),
    two_zero h (z:=t3) (by decide)]

theorem short_price (p : Twice P) (l : 3≤P.length) (u : P.length≤6) :
    zeroes (bit P)+ones (bit P)+twos (bit P)+threes (bit P) ≤
       8*P.length-8+(if P.length=6 then 2 else 0) := by
  rw [←weights p]
  have e := Woodcock.all_prices 3 P p (by omega)
  have s : 8*Woodcock.peak P.length≤16*(8*P.length-8+(if P.length=6 then 2 else 0)) :=
    (by decide +kernel : ∀ k : Fin 7, 3≤k.val →
      8*Woodcock.peak k.val≤16*(8*k.val-8+(if k.val=6 then 2 else 0))) ⟨P.length,by omega⟩ l
  omega

end Ternary.Nunbird
