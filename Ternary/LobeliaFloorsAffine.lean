import Ternary.LobeliaCellsPass

/-! An exact expression outside the two-axis table. -/
namespace Ternary.LobeliaFloors
open Cycle Lift
set_option maxHeartbeats 16920000
set_option maxRecDepth 16926

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
variable {A B : List LetterPair}

theorem affine (h : Shared A B) (m : 6<A.length+B.length) :
    pageCost (A.length+B.length) (sheet A) (sheet B)+
    271966*area (shade2 (sheet A))=9*fund+255968*(A.length+B.length) := by
  let P := joinPage (sheet A) (sheet B)
  let G := shade2 (sheet A)
  let Z := tie (sheet A) (sheet B)
  have he : ∀ x y, slot (A.length+B.length) P G Z x y + 271966*G x y =
      fund+127984*P x y := by
    intro x y
    exact big_entry _ _ _ _ _ _ _ m ((sheet_shape A).limit x y)
  have hm : area P=2*(A.length+B.length) := h.frame.even.trans (congrArg (2*·) h.mass)
  have e := congrArg area (funext (fun x => funext (he x)))
  simp only [area_add,area_scale,area_const,hm] at e
  unfold pageCost
  change area (slot _ P G Z)+271966*area G=_
  omega

theorem price_sorted (h : Shared A B) (e : A.length≤B.length) :
    priceFor (area (shade2 (sheet A))) A.length B.length ≤
      pageCost (A.length+B.length) (sheet A) (sheet B) := by
  unfold priceFor
  split
  · next m =>
    rw [Nat.min_eq_left e,Nat.max_eq_right e]
    exact pair_lower h m (verified_pairs e m)
  · next m =>
    have := affine h (by omega)
    omega

theorem floor_for_pair (h : Shared A B) :
    priceFor (area (shade2 (sheet A))) A.length B.length ≤
      pageCost (A.length+B.length) (sheet A) (sheet B) := by
  rcases Nat.le_total A.length B.length with f|f
  · exact price_sorted h f
  rw [price_swap,flip_cost h,show shade2 (sheet A)=shade2 (sheet B) from h,Nat.add_comm]
  exact price_sorted (Eq.symm h) f

end Ternary.LobeliaFloors
