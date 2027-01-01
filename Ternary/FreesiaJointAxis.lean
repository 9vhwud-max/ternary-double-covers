import Ternary.FreesiaCutSum

/-! An active direction cuts the marked list into nonempty classes. -/
namespace Ternary.FreesiaJoint
open Cycle Lift
set_option maxHeartbeats 17410000
set_option maxRecDepth 17416

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaCut
noncomputable def crossAt (L : List (Box d)) (c : Window d) (i : Fin d) :=
  forward (fun a b => test (Varies L c a b i)) (units L c)

theorem axis_cut (h : Double L) (c : Window d) (i : Fin d) :
    countAt L c*tick L c i ≤ crossAt L c i + tick L c i := by
  by_cases t : tick L c i=1
  · by_cases hz : countAt L c=0
    · simp [hz]
    obtain ⟨b,hb⟩ : ∃ b, b ∈ units L c := by
      cases s : units L c with
      | nil => exact False.elim (hz (by simp [countAt,s]))
      | cons a x => exact ⟨a,by simp⟩
    obtain ⟨e,he,p⟩ := opposite h hb i t
    have g := cut_size (units L c) (fun a => omission (axis a i))
      ⟨e,he,b,hb,p.2⟩
    simpa [crossAt,countAt,Varies,t] using g
  have := tick_le L c i
  simp [show tick L c i=0 by omega]

end Ternary.FreesiaJoint
