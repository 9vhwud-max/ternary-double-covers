import Ternary.AsphodelNeighborsAperture

/-! Joint localization of the obstruction. -/
namespace Ternary.AsphodelNeighbors
open Cycle Lift
set_option maxHeartbeats 15590000
set_option maxRecDepth 15596

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
open AsphodelSwing
open AsphodelStep
theorem cannot (h : Double L) (p : Fan L (child z k t) z i j k a)
    {a' : Ink} (q : Fan L (child z l u) z i j l a')
    (sz : b∈units L z) (bk : b∈units L (child z k t)) (bl : b∈units L (child z l u))
    (ci : dirty L i k l z=0) (cj : dirty L j k l z=0) (cc : blemish L k l z=0)
    (ck : Clear L (child z k t) i j l) (cl : Clear L (child z l u) i j k) : False := by
  have h0 := fans_agree h p q
  subst a'
  obtain ⟨m,mt,mx⟩ := unused p.left
  obtain ⟨r,ru,ry⟩ := unused q.left
  rcases off_diagonal h p q sz bk bl ci cj cc mt ru mx ry with ⟨w,hw⟩|⟨w,hw⟩
  · have t0 := ck _ (in_source (a:=a) (y:=w) (r:=r) p.left.ik p.right.ik)
    omega
  have kl := (sound_pair h p.left.end_tick q.left.end_tick cc).1
  rw [site_rev kl] at hw
  have t0 := cl _ (in_source (a:=a) (y:=w) (r:=m) q.left.ik q.right.ik)
  omega

end Ternary.AsphodelNeighbors
