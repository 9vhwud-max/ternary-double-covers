import Ternary.MaskLinkAvoid

/-! A three-coordinate hereditary restriction suffices for safety. -/
namespace Ternary.MaskLink
open Cycle Lift
set_option maxHeartbeats 8960000
set_option maxRecDepth 8966

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
open MaskAim (Mild Steady)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (special sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSpot (prod)
open MaskSlope (frame score project)
open MaskSource (mask trace Seen Guard)
open MaskLine (price charge)
open MaskForce (save Reads)
open MaskPower (Wide)
open MaskBlock (loss)
open MaskCorner (high reserve)
open MaskProof (total mass piece)
open MaskWord (expense)
open Amberwing (tag)
open Suncrest (Full old lookup label source)
open Chart (restrictList shrink)
def Transport (u v : Side) (a : Hue) :=
  (u=Side.omitOne a → tag v=a) ∧ (v=Side.omitOne a → tag u=a)

def Linked (L : List (Box d)) (e : Colors d) :=
  ∀ b∈L, ∀ c∈L, ∀ i l j, Full L i → Full L l → Full L j → i≠l →
    coord b i=Side.omitOne (e i) → coord c i=Side.one (e i) →
    coord b l=Side.omitOne (e l) → Transport (coord b j) (coord c j) (e j)

theorem safe {L : List (Box d)} {e : Colors d} (a : Linked L e) (f : ∀ i, Full L i) :
    MaskList.Safe L e := by
  rintro b p c q ⟨⟨l,k,t,g,v⟩,m,⟨i,u,r⟩,y,h,w⟩
  have z (j : Fin d) (d0 : mask e b j=true) :=
    avoid (e:=e) h j (away _ _) (of_decide_eq_true d0)
  have k0 : ∃ j, i≠j ∧ mask e b j=true := by
    by_cases k1 : i=l
    · subst i; exact ⟨k,t,v⟩
    exact ⟨l,k1,g⟩
  obtain ⟨l0,t0,k2⟩ := k0
  apply m
  funext j
  have s := a b p c q i l0 j (f _) (f _) (f _) t0 (z i u) r (z _ k2)
  cases n : mask e b j
  · apply Bool.eq_false_iff.mpr
    intro b1
    have b2 : word b j=e j :=
      s.2 (external w j n (of_decide_eq_true b1))
    have b3 : mask e b j=true := decide_eq_true b2
    rw [n] at b3
    contradiction
  exact decide_eq_true (show word c j=e j from s.1 (z j n))

end Ternary.MaskLink
