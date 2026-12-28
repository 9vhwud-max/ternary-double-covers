import Ternary.ShearwaterTwo

/-! Remove the common intersection of two entries with the same letter. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open OpalMerge
open scoped Classical
variable {d : Nat} {A : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


/-- If two letters agree, the carry is exactly one actual intersection. -/
theorem no_repeat (h : Heavy A)
    (i : Fin (d+1)) {a b c : Box (d+1)} {x y : Fin 3} {R : List (Box (d+1))}
    (l : R.length+3=A.length) (r : ∀ t, tally A t = hit a t+hit b t+hit c t+tally R t)
    (p : ∀ u, (hit (shrink a i) u + hit (shrink b i) u + hit (shrink c i) u) % 2 = 0)
    (ea : axis a i=.one x) (eb : axis b i=.one x) (ec : axis c i=.one y) :
    False := by
  obtain ⟨P,k,u⟩ := meet a b
  refine join_cost h i R P (shrink c i) x y (by omega) ?_
  intro t
  rw [r,u,Kite.selectAt a t i,Kite.selectAt b t i,Kite.selectAt c t i,ea,eb,ec,Nat.add_mul]
  have a0 := hitBit (shrink a i) (shrink t i)
  have b0 := hitBit (shrink b i) (shrink t i)
  have c0 := hitBit (shrink c i) (shrink t i)
  have e := p (shrink t i)
  have hx : (Side.one x).hit (axis t i)=0 ∨ (Side.one x).hit (axis t i)=1 := by
    simp only [Side.hit];split <;> omega
  rcases hx with z|z <;> rcases a0 with w|w <;>
    simp only [z,w,Nat.zero_mul,Nat.one_mul] <;> omega

end Ternary.Shearwater
