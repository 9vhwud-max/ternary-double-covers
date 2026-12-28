import Ternary.SungrebeInduction

/-! Two strengthened entries for the four-slot table. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

/-- With up to three ordinary templates a single incoming sheet
is charged just one unit, without any extra rounding term. -/
theorem one_sheet (hs : Solid A) (hd : Drawn A T) (ht : Filled A M [e])
    (hh : T.length≤3) : 2^d+groups A≤size A M+1 := by
  have h := four_budget d (x:=0) hs hd ht (by rw [List.length_singleton];omega) (by simp [Enough])
  exact h

/-- Matching patterns on just the first two of four sheets are enough. -/
theorem aligned_pair (hs : Solid A) (hd : Drawn A []) (ht : Filled A M (e::f::R))
    (hu : Aligned e f) (hh : R.length=2) :
    2^d+groups A≤size A M+6 := by
  have hp : Enough 0 (e::f::R) 2 :=
    ⟨fun _ => .inr ⟨⟨e,f,R,rfl,hu⟩,Nat.le_refl _⟩,fun _ => by decide,fun _ _ => by decide⟩
  have h := four_budget d hs hd ht (by simp [hh]) hp
  unfold Price at h
  simp only [List.length_cons,hh] at h
  omega

end Ternary.Sungrebe
