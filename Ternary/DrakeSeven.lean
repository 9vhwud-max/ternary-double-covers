import Ternary.DrakeCarry

/-! With seven lines and at most five pairs the carry cannot be waived. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)
open Sora Myrtle Hazel Ibis Petrel

variable {A : List (Box 6)}

theorem seven (H : Small A) : 18≤C A 3 := by
  have w : sumCuts weak A=0 := by
    have u (i v) : weak (restrictList A i v) = 0 := by
      have y := H.no_weak i v
      unfold weak at y ⊢
      split at y
      · exact (y rfl).elim
      · next z => rw [ite_eq_right z]
    have q : sumCuts weak A=sumCuts (fun _ => 0) A := by
      unfold sumCuts; simp only [u]
    rw [q,const_sum]
  have := carry H.double
  have := H.a; have := H.b; have := H.c
  have := mod32 H.double
  omega

theorem rate6 (h : Double A) : 182≤rate A := by
  apply Nat.le_of_not_lt
  intro l
  obtain ⟨a,b,c,t,_⟩ := (Canary.remaining h).mp l
  have := seven (A:=A) ⟨h,a,b,by omega⟩
  omega

end Ternary.Drake
