import Ternary.TagRankLocked

/-! Four equal charges and the cost of the repeated cell. -/
namespace Ternary.TagHeavy
open Cycle Lift
set_option maxHeartbeats 7850000
set_option maxRecDepth 7856

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagBlock (Link)
open TagExterior (Square value plane)
open TagGap (DoubleCell)
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
/-- Price the four single slots, with a separate credit on the two repeated ones. -/
theorem four_plus (g : Tables d) {u v : Six} (n : u≠v)
    (a b : Nat) (p : ∀ s, s≠u → s≠v → a≤b*area (g s)) :
    4*a+b*area (g u)+b*area (g v)≤b*bill g := by
  let credit : Six → Nat := fun s =>
    a+(if s=u then b*area (g u) else 0)+(if s=v then b*area (g v) else 0)
  let full : Six → Nat := fun s =>
    b*area (g s)+(if s=u then a else 0)+(if s=v then a else 0)
  have q : sum6 credit≤sum6 full := by
    apply sum_le
    intro s
    by_cases m : s=u
    · subst s; simp [credit,full,n,Nat.add_comm]
    by_cases w : s=v
    · subst s; simp [credit,full,m,Nat.add_comm]
    simpa [credit,full,m,w] using p s m w
  unfold credit full at q
  rw [sum_add,sum_add,one6,one6,sum_add,sum_add,one6,one6,sum_mul] at q
  have k : sum6 (fun _ => a)=6*a := by simp only [sum6]; omega
  rw [k] at q
  unfold bill
  omega

theorem active_point {W : Atlas d} {g : Tables d} {i j : Fin d} {t : Six}
    (r : Link W g t i j) : ∃ x, value W g i j x t≠0 := by
  obtain ⟨y,e⟩ := r.active
  exact ⟨paint (W t) y,by simpa only [value,observe_paint] using e⟩

end Ternary.TagHeavy
