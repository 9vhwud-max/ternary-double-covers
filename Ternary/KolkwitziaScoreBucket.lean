import Ternary.KolkwitziaPalettePoint

/-! Sum an arbitrary nonnegative charge by colour. -/
namespace Ternary.KolkwitziaScore
open Cycle Lift
set_option maxHeartbeats 19320000
set_option maxRecDepth 19326

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaPalette

noncomputable def bucket (X : List α) (g : α → β) (w : α → Nat) (b : β) :=
  total X (fun x => test (g x=b)*w x)

theorem bucket_dot (X : List α) {T : List β} (h : T.Nodup)
    {g : α → β} (v : ∀ x ∈ X, g x ∈ T) (w : α → Nat) (f : β → Nat) :
    total T (fun b => f b*bucket X g w b)=total X (fun x => w x*f (g x)) := by
  simp only [bucket,← total_scale]
  rw [transpose]
  apply equal_on
  intro x hx
  have e : test (g x∈T)*f (g x)=f (g x) := by rw [yes (v x hx),Nat.one_mul]
  rw [←e]
  rw [←point_hit (g x) f h,← total_scale]
  apply equal_on
  intro b _
  ac_rfl

end Ternary.KolkwitziaScore
