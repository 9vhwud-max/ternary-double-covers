import Ternary.JackdawPay

/-! Choose a coordinate in the last block. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

theorem letter_children (ih : Stage d) (p : FlareCut.Balanced L) (s : Series L)
    {e : Nat} (he : e≤1) (h : CheckAt L U e) (i : Fin (d+1)) (v : Fin 3) :
    Enough (restrictList L i v) (restrictList U i v) e :=
  ih.plain _ _ (LimeProfile.fixed p i v) (descend_series (child_fixed L i v) s)
    e he (fixed_check h i v)

theorem no_three (ih : Stage d) (p : FlareCut.Balanced L) (s : Series L)
    {e : Nat} (he : e≤1) (h : CheckAt L U e) {i : Fin (d+1)} (n : ¬Tri L i) :
    Enough L U e := by
  have z := ih.plain _ _ (LimeFree.evenSingles p i)
    (descend_series (child_free L i) s) 0 (by decide) (fresh p (each h i) n)
  apply settle i (letter_children ih p s he h i) z
  have := reach_base L i;omega

theorem basic_step (ih : Stage d) (p : FlareCut.Balanced L) (s : Series L)
    {e : Nat} (he : e≤1) (h : CheckAt L U e) : Enough L U e := by
  by_cases z : ∃ i, Solo L i
  · obtain ⟨i,q,b⟩ := choose_cut ih p s z h
    by_cases t : Tri L i
    · apply settle i (letter_children ih p s he h i) b
      have := reach_all t q
      have : live L ≤ 1 := by unfold live;split <;> decide
      omega
    exact no_three ih p s he h t
  exact (Hoopoe.all_levels (d+1)).basic L U p
    (fun i a => (z ⟨i,a⟩).elim) e he h

theorem stages (d : Nat) : Stage d := by
  induction d with
  | zero => exact first_stage
  | succ d ih =>
    exact ⟨fun _ _ p s _ e h => basic_step ih p s e h,
      fun _ _ p s _ t h => stopped ih p s t h,
      fun _ _ p s _ t h => brief ih p s t h,
      fun _ _ p s i j => paired ih p s i j⟩

theorem series_floor (p : FlareCut.Balanced A) (s : Series A) (h : Fills A M) :
    2^d+live A ≤ A.length+M.length :=
  (stages d).plain A M p s 0 (by decide) (fills_zero h)

end Ternary.Jackdaw
