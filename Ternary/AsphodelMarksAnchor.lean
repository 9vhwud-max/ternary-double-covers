import Ternary.AsphodelOpenTest

/-! Count all common columns against one of them. -/
namespace Ternary.AsphodelMarks
open Cycle Lift
set_option maxHeartbeats 15800000
set_option maxRecDepth 15806

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open Tigerfinch Topaza AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelSpill
open AsphodelClash (localized)
open AsphodelWitness AsphodelFuse
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelTrigger
open AsphodelOpen
theorem width_from (h : Double L) (p : Common L R q t z b k l m i) :
    sumI (fun j => test (Common L R q t z b k l m j)) ≤ 6*q := by
  have f (j : Fin d) : test (Common L R q t z b k l m j) ≤
        blemish L i j (child z k t) + blemish L i j (child z l t) +
        blemish L i j (child z m t) + toll L R z i j k l +
        toll L R z i j k m + toll L R z i j l m := by
    by_cases g : Common L R q t z b k l m j
    · rw [yes g]; exact common_pair h p g
    rw [no g]; exact Nat.zero_le _
  have a0 := sumI_mono f
  simp only [sumI_add] at a0
  have hk := p.first.cut
  have hl := p.second.cut
  have hm := p.third.cut
  have hkl := p.kl.thin
  have hkm := p.km.thin
  have hlm := p.lm.thin
  unfold rowLoss at hk hl hm
  unfold strain at hkl hkm hlm
  omega

end Ternary.AsphodelMarks
