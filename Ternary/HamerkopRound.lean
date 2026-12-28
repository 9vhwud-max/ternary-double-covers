import Ternary.HamerkopChoose

/-! Pricing the adaptive choice with the current set of mixed coordinates. -/
namespace Ternary.Hamerkop
open Lower Chart
set_option maxHeartbeats 2740000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Kittiwake Silvereye
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {C : List (Ticket d)} {P Q : Ticket d} {S : Fin d → Prop}
  {D : List (Ticket (d+1))} {i : Fin (d+1)}

theorem calculate (p : FlareCut.Balanced A) (v : Play A M (Solo A))
    (q : Prepared A M C) (h : Financed A M C) : Enough A M C.length := by
  induction d with
  | zero => exact Kittiwake.finish p ⟨fun j => Fin.elim0 j,fun _ _ j => Fin.elim0 j⟩ h
  | succ d ih =>
    by_cases t : ∃ i, Solo A i
    · obtain ⟨i,F,r,b,z⟩ := ready_cut p v q t
      refine close_node b (fun j => ?_) ?_
      · have e := pull_letter A M i j
        have c := child_fixed A i j
        exact ih (LimeProfile.fixed p i j) (play_down e (fun _ u => solo_old c u) v)
          (incoming e c q _) (letter_funded h i j)
      exact ih (LimeFree.evenSingles p i)
        (play_down (pull_free A M i) (fun _ u => solo_old (child_free A i) u) v)
        z (free_funded h r)
    exact pure_price p (fun j e => t ⟨j,e⟩) q.1.1 h

theorem at_start (p : FlareCut.Balanced A) (v : Play A M (Solo A))
    (h : Fills A M) : Enough A M 0 :=
  calculate (C:=[]) p v (rested (by trivial) (by simp [Inactive])) (fun x => .inl (h x))

end Ternary.Hamerkop
