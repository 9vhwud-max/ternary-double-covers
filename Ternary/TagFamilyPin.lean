import Ternary.TagFamilyCentre

/-! The four single differences can depend only on that axis. -/
namespace Ternary.TagFamily
open Cycle Lift
set_option maxHeartbeats 7890000
set_option maxRecDepth 7896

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
open TagHeavy (active_point four_plus extra)
open TagMap (Triple)
open Sandjay (along)
open TagInduction (cube scale floor_one base weight cube_pay square_pay)
open TagCritical (Apart move2)
def Pinned (f : Bits d → Nat) (p q l : Fin d) :=
  ∀ x y : Bits d, x l=y l → bend f p q x=bend f p q y

theorem same_read {W : Atlas d} {g : Tables d} {p q l : Fin d} {t : Six}
    (z : ∀ k, Moves W g t p q k → k=l) (x y : Colors d) (e : x l=y l) :
    value W g p q x t=value W g p q y t := by
  apply bridge (fun w => value W g p q w t) (fun k => k≠l)
  · intro k n w a b
    exact Classical.byContradiction fun m => n (z k ⟨w,a,b,m⟩)
  intro k n
  have u : k=l := Classical.byContradiction n
  rw [u,e]

theorem pin {W : Atlas d} {g : Tables d} {p q l : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t p q) (c : DoubleCell W t p q u v)
    (z : ∀ k, Moves W g t p q k → k=l) (s : Six) (m : s≠u) (n : s≠v) :
    Pinned (g s) p q l := by
  intro x y e
  let a := paint (W s) x
  let b := paint (W s) y
  have k : a l=b l := by simp only [a,b,paint,e]
  have j := same_read z a b k
  have f : value W g p q a s=value W g p q b s := by
    by_cases w : s=t
    · rw [w]; exact j
    have v1 := opposite h r c w m n a
    have v2 := opposite h r c w m n b
    omega
  simpa only [value,a,b,observe_paint] using f

end Ternary.TagFamily
