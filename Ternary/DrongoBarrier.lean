import Ternary.DrongoTensor

/-! An exponential gap for the valuation on unrestricted panel low bits. -/
namespace Ternary.Drongo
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

variable {U : List (List (Box d))}

theorem sum_price (h : ∀ C∈U, Panel C) : Railbird.base U firstBit≤U.length := by
  have g := total_le U (fun C => save (firstBit C)) (fun _ => 1)
    (fun C m => low_price (h C m))
  rw [total_const,Nat.one_mul] at g
  exact g

/-- A local obstruction for low signals; it is not a family of mixed covers. -/
theorem exponential (n : Nat) :
    ∃ U : List (List (Box (3*n))), WholeCube U ∧ U.length=7^n ∧
      save (together U firstBit)=8^n ∧ Railbird.base U firstBit≤7^n ∧
      8^n≤7^n+spill U firstBit := by
  obtain ⟨V,v,z⟩ := build n
  have u : save (together V firstBit)=8^n := by
    rw [v.2,uniform,Nat.pow_mul];simp
  have x := sum_price v.1
  have q := together_price V firstBit
  exact ⟨V,v,z,u,by omega,by omega⟩

end Ternary.Drongo
