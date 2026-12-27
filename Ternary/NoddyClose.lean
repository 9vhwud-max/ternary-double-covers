import Ternary.NoddyMasks

/-! Eliminate the unknown number of all-pair masks and transfer the strict bound. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem reverse_cost (p : FlareCut.Balanced A) (a : Safe A) (h : Fills A M) :
    8*(2^d+1)+total A Tide.other≤8*(A.length+M.length+total M Quartz.bonus) := by
  have g : ∀ j, total A (fun b => Tide.unit (axis b j))≤6 := by
    intro j
    have u : Tide.unit=Hawfinch.unit := by
      funext s;cases s <;> rename_i v <;> revert v <;> decide +kernel
    rw [u]
    exact a _
  have := frequencies p h g
  omega

theorem combined (p : FlareCut.Balanced A) (a : Safe A) (q : Apart A) (h : Fills A M) :
    16*2^d+chip A+total A Tide.other≤16*(A.length+M.length)+fund A := by
  have := reverse_cost p a h
  have y := point_free p a q (kept_ok h)
  have := kept_len M
  unfold Floor at y
  omega

theorem strict_fills (p : FlareCut.Balanced A) (a : Safe A) (q : Apart A) (h : Fills A M) :
    Enough A M 0 := by
  have := combined p a q h
  have := fund_cost a q
  have := minimum_chip A
  unfold Enough
  have z : live A≤1 := by unfold live;split <;> decide
  omega

theorem six_separate (h : Mixed A M) (u : A≠[])
    (a : ∀ j, Rich A j → singlesAt A j≤6)
    (q : ∀ j, Rich A j → Separate A (Rich A) j) :
    2^d<A.length+M.length := by
  apply Nat.lt_of_not_ge
  intro n
  obtain ⟨r,L,U,f,b,g,m⟩ := locate h u n
  apply m.fails
  apply strict_fills m.even _ _ m.filling
  · intro j
    by_cases z : Solo L j
    · exact Nat.le_trans (singles_frame g j) (a _ (rich_frame g (m.rich z)))
    have t : (singles L j).length=0 := by
      apply List.length_eq_zero_iff.mpr
      apply Classical.byContradiction;intro e
      obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ e
      obtain ⟨d,hd,hy⟩ := List.mem_flatMap.mp hc
      obtain ⟨p,_⟩ := List.mem_replicate.mp hy
      unfold HaloAxis.flag at p
      cases h' : axis d j with
      | one v => exact z ⟨d,hd,v,h'⟩
      | omitOne v => rw [h',show DawnMix.size (.omitOne v)=2 from side_mass _] at p;omega
    rw [LimeProfile.singles] at t
    change singlesAt L j=0 at t
    omega
  intro j x hx y
  have t : Solo L j := ⟨x,hx,y⟩
  have w : Separate A (Remain L f) (f j) := by
    rintro c hc e _ ⟨k,hk,rfl⟩
    exact q _ (rich_frame g (m.rich t)) _ hc e _ (rich_frame g (m.rich hk))
  exact separate_frame g w x hx y

end Ternary.Noddy
