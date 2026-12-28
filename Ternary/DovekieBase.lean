import Ternary.DovekieBonds

/-! The prices when only the exceptional axis remains. -/
namespace Ternary.Dovekie
open Lower Chart
set_option maxHeartbeats 2620000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}

theorem single_count (L : List (Box 0)) : hits L ()=L.length := by
  change total L (fun _ => 1)=L.length
  rw [total_const,Nat.one_mul]

theorem single_floor {A M : List (Box 1)} (p : Even A) (h : Covers A M T) :
    4≤2*(A.length+M.length)+num T := by
  by_cases a : A=[]
  · subst A
    have t (y : Cut) : 1 ≤ (crop y M).length+(if T y then 1 else 0) := by
      split
      · omega
      · next z =>
        have f := h y () (.inr z)
        unfold paidAt at f
        rw [hits_crop M y (show Window 0 from ()),single_count,show hits ([] : List (Box 1)) (y,())=0 from rfl,
            show bit ([] : List (Box 1)) (y,())=0 by change (0:Nat)/2%2=0;decide] at f
        omega
    have b := t (some 0)
    have c := t (some 1)
    have r := t (some 2)
    have s := t none
    have j := crop_len M
    simp only [num,Greylag.four,List.length_nil] at j ⊢
    omega
  cases A with
  | nil => contradiction
  | cons b B =>
    cases B with
    | cons c B => simp only [List.length_cons];omega
    | nil =>
      obtain ⟨w,m⟩ := has_mark b
      have j := hits_even p w
      unfold hits at j
      rw [total_cons,m,show total ([] : List (Box 1)) (mark w)=0 from rfl] at j
      contradiction

theorem start {A M : List (Box 1)} (p : Even A) (h : Covers A M T) : Bonds A M T := by
  have x := single_floor p h
  refine ⟨start_full p h,fun n => ?_,fun n => ?_,wide_cost p (fun _ _ => trivial) h⟩ <;>
    omega

end Ternary.Dovekie
