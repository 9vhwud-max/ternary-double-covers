import Ternary.GreylagOrder

/-! A strict mixed bound for a nonempty ordered ordinary list. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

theorem mixed_even (h : DawnMix.Mixed L M) : Twice L := by
  intro x
  have := h x
  omega

theorem mixed_charge (h : DawnMix.Mixed L M) (w : Window j) :
    1 ≤ bit L w + total M (mark w) := by
  have he : (fun t => tally L t+2*tally M t)=(fun _ => 2) := funext h
  have hx := mass_two w
  rw [←he,mass_add,mass_mul,mass_tally,mass_tally] at hx
  have hm : total M (vol w)%2 = total M (mark w)%2 := by
    clear h he hx
    induction M with
    | nil => rfl
    | cons b M ih =>
      rw [total_cons,total_cons,Nat.add_mod,ih,mark]
      omega
  unfold bit
  omega

theorem ordered_bound (h : DawnMix.Mixed L M) (hr : Ready L) :
    2^j+live L ≤ L.length+M.length := by
  have hc : Sound L := ⟨even (mixed_even h),hr⟩
  have hs : regular [L] := by simpa [regular] using hc
  have ht : Test [L] M 0 := by
    intro w _
    simpa using mixed_charge h w
  simpa [groups,size] using full_test hs ht

theorem staircase (h : DawnMix.Mixed L M) (hs : ∀ b∈L, Stair b)
    (hne : L≠[]) : 2^j < L.length+M.length := by
  have ht := ordered_bound h (stair_ready hs)
  simp [live,hne] at ht
  omega

theorem staircase_double (h : Double L) (hs : ∀ b∈L, Stair b) :
    2^j < L.length := by
  have hm : DawnMix.Mixed L [] := by intro x; rw [h x]; rfl
  have he : L≠[] := by
    intro e
    subst L
    have ht := ordered_bound hm (stair_ready hs)
    have : 0 < 2^j := Nat.pow_pos (by decide)
    simp at ht
  exact staircase hm hs he

end Ternary.Greylag
