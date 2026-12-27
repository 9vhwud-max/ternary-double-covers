import Ternary.NoddyFrequency

/-! Strip point-only masks and amortize the potential over actual occurrences. -/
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


def kept (M : List (Box d)) := M.filter fun b => !(Quartz.bonus b == 1)

theorem kept_len (M : List (Box d)) :
    (kept M).length+total M Quartz.bonus=M.length := by
  unfold kept
  induction M with
  | nil => rfl
  | cons b M ih =>
    rw [total_cons]
    have r : Quartz.bonus b=0 ∨ Quartz.bonus b=1 := by unfold Quartz.bonus;split <;> simp
    rcases r with h|h <;> simp only [List.filter_cons,h] <;> simp <;> omega

theorem kept_ok (h : Fills A M) : CheckAt A (kept M) 1 := by
  intro w u
  rcases u with f|⟨j,t⟩
  · contradiction
  have g : Paid A M w := h w
  by_cases e : 0<Active.count M w
  · obtain ⟨b,hb,q⟩ := witness e
    obtain ⟨x,hx⟩ := mark_one q t
    have n : Quartz.bonus b≠1 := by
      intro z
      obtain ⟨v,hv⟩ := (Quartz.complete _).mp z j
      rw [hv] at hx;contradiction
    have p := pay_mem (A:=kept M) (List.mem_filter.mpr ⟨hb,by simp [n]⟩) q
    unfold Paid;omega
  unfold Paid at *;omega

theorem single_price {b} (q : Apart A) (hb : b∈A) :
    sumI (fun j => Hawfinch.unit (axis b j)) ≤ Tide.other b := by
  by_cases e : Quartz.bonus b=1
  · have r (j) : Hawfinch.unit (axis b j)=0 := by
      obtain ⟨x,hx⟩ := (Quartz.complete _).mp e j
      rw [hx,Hawfinch.unit,show DawnMix.size (.omitOne x)=2 from side_mass _]
    simp only [r,sumI_zero];exact Nat.zero_le _
  have t : Tide.other b=1 := by
    unfold Tide.other Quartz.bonus at *
    split at e <;> simp_all
  obtain ⟨j,a⟩ : ∃ j, ∃ v, axis b j=.one v := by
    apply Classical.byContradiction
    intro n
    apply e
    apply (Quartz.complete _).mpr
    intro j
    cases h : axis b j with
    | one v => exact (n ⟨j,v,h⟩).elim
    | omitOne v => exact ⟨v,rfl⟩
  rw [t,←sumI_delta j]
  apply sumI_mono;intro i
  by_cases u : i=j
  · rw [ite_eq_left u,Hawfinch.unit]
    have := Flare.sizes (axis b i);omega
  obtain ⟨v,hv⟩ := have_pair q _ hb a u
  rw [hv,Hawfinch.unit,show DawnMix.size (.omitOne v)=2 from side_mass _];exact Nat.zero_le _

theorem fund_cost (s : Safe A) (q : Apart A) : fund A≤total A Tide.other := by
  have m : fund A≤sumI (singlesAt A) := by
    apply sumI_mono
    intro j
    have := s j
    unfold stake;repeat' first | omega | split
  apply Nat.le_trans m
  change sumI (fun j => total A (fun b => Hawfinch.unit (axis b j)))≤_
  rw [sumI_swap A (fun j b => Hawfinch.unit (axis b j))]
  apply total_le
  intro b hb;exact single_price q hb

end Ternary.Noddy
