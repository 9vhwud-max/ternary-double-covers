import Ternary.SungrebeTariff

/-! Four incoming sheets cost four extra units, or two at a clash. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

theorem just_low (h : S.length=0)
    (hh : total Q extra+Greylag.four (fun u => tariff (cutSheets u Q).length)≤2*x+1) :
    Pay S Q x := by
  intro F hf
  have hz : F=[] := List.length_eq_zero_iff.mp (by omega)
  have he (u) : (cutSheets u S).length=0 := Nat.eq_zero_of_le_zero
    (Nat.le_trans (cut_bound _ _) (Nat.le_of_eq h))
  refine ⟨_,?_,hh⟩
  intro u
  rw [he u]
  simpa [Flycatcher.child,hz] using due_empty (cutSheets u Q)

theorem all_four (h : S.length=0) (l : Q.length=4) (hr : Ready Q)
    (hx : 4≤x) : Pay S Q x := by
  apply just_low h
  obtain ⟨a,ha,i,hi⟩ := hr.resolve_left (by omega)
  have h1 : admits none a.1=1 := by rw [hi];exact star_one i
  have hk := keeps_one ha h1
  have hb := (slot_count Q).2
  have hm := sheet_total Q
  simp only [Greylag.four] at hm ⊢
  by_cases hz : (cutSheets none Q).length=4
  · have := price_sum (a:=(cutSheets (some 0) Q).length)
      (b:=(cutSheets (some 1) Q).length) (c:=(cutSheets (some 2) Q).length) (by omega)
    have := cost_le (cutSheets none Q).length
    omega
  have ht : tariff (cutSheets none Q).length+total Q extra≤3 := by
    unfold tariff; split <;> omega
  have hf := two_prices (fun i => (cutSheets (some i) Q).length)
    (fun i => Nat.le_trans (cut_bound Q _) (Nat.le_of_eq l)) (by
      rw [←l];exact sole ha h1)
  omega

theorem conflict (h : S.length=0) (l : Q.length=4) (ho : Oppose Q)
    (hx : 2≤x) : Pay S Q x := by
  apply just_low h
  obtain ⟨hk,hv⟩ := no_full ho
  have hb := (slot_count Q).2
  have hm := sheet_total Q
  have ha := hv 0
  have hh := hv 1
  have hc := hv 2
  simp only [Greylag.four] at hm ⊢
  by_cases hz : (cutSheets none Q).length=4
  · have := short_sum (a:=(cutSheets (some 0) Q).length)
      (b:=(cutSheets (some 1) Q).length) (c:=(cutSheets (some 2) Q).length)
      (by omega) (by omega) (by omega) (by omega)
    have := cost_le (cutSheets none Q).length
    omega
  have ht : tariff (cutSheets none Q).length+total Q extra≤2 := by
    unfold tariff;split <;> omega
  have hp {n : Nat} (hn : n<Q.length) : tariff n≤1 := by
    unfold tariff;split <;> omega
  have := hp ha
  have := hp hh
  have := hp hc
  omega

end Ternary.Sungrebe
