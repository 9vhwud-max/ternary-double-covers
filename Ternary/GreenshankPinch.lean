import Ternary.GreenshankFlow

/-! An additive point price and the exact one-list cost ledger. -/
namespace Ternary.Greenshank
open Lower Chart
set_option maxHeartbeats 2590000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}

theorem live_single (B : List (Box (d+1))) :
    2*live B+toll [B] ≤ Greylag.four (fun u => live (crop u B)) := by
  simpa [groups,descend] using step_groups [B]

theorem pinch (e : Even B) (i : Fin 3) (x : Point d) :
    2*peakAt B (i,x) ≤ Greylag.four (fun u => peakAt (crop u B) x) := by
  refine Nat.le_trans (show 2*peakAt B (i,x) ≤ max (2*live B) (2*(tally B (i,x)/2)) from ?_) ?_
  · unfold peakAt;omega
  apply Nat.max_le.mpr
  constructor
  · exact Nat.le_trans (crop_live B) (four_mono fun u => Nat.le_max_left _ _)
  have hh (u : Cut) : tally (crop u B) x ≤ 2*peakAt (crop u B) x := by
    have := Rosefinch.at_point (even_crop e u) x
    unfold peakAt;omega
  have r := Nat.le_trans (point_flow B i x) (four_mono hh)
  simp only [Greylag.four] at r ⊢
  omega

theorem sound_single (p : Pure L) (e : Even L) : regular [L] := by
  have h : Sound L := ⟨e,stair_ready (fun b hb => pure_stair (p b hb))⟩
  simpa [regular] using h

theorem price_one {a : Nat} (reg : regular [L]) (h : Test [L] M a) (lo : a≤1) :
    2^d + live L ≤ L.length+M.length+a := by
  simpa [Greylag.size,groups] using induction_bound [L] M a lo reg h

theorem peel_test {a : Nat} (reg : regular [B]) (t : Test [B] P a) (u : Cut) :
    Test [crop u B] (crop u P) (policy [B] a u) := by
  simpa [descend] using inherit_test reg t u

theorem four_cost (B P : List (Box (d+1))) :
    Greylag.four (fun u => (crop u B).length + (crop u P).length)=2*(B.length+P.length) := by
  rw [four_add,crop_len,crop_len,Nat.mul_add]

end Ternary.Greenshank
