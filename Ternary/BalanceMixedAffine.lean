import Ternary.BalanceMixedChoice

/-! Two rare letters per projected column exclude all marked links. -/
namespace Ternary.BalanceMixed
open Cycle Lift
set_option maxHeartbeats 8250000
set_option maxRecDepth 8256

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
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
open TagSix (Rare)
open TagSymmetry (Solo Exclusive)
theorem alone {W : Atlas d} {i : Fin d} {s : Six} {a : Hue}
    (p : Rare W i a) (u : W s i=a) : Solo W s i :=
  fun t n y => n (p t s (y.trans u) u)

theorem not_end {W : Atlas d} (f : Full W) {i : Fin d} (p : Duo W i) :
    ¬Exclusive W i := by
  obtain ⟨a,b,n,q,r⟩ := p
  obtain ⟨s,x⟩ := f i a
  obtain ⟨t,y⟩ := f i b
  intro e
  have u := e s t (alone q x) (alone r y)
  subst t
  exact n (x.symm.trans y)

theorem affine {W : Atlas d} {g : Tables d} {E : Bits d} {e r : Colors d}
    (c : Exact W g) (f : Full W) (m : Valid E e r)
    (p : Sparse W E e) (q : Sparse W E r) : Affine W g E e r := by
  have single (s : Six) (i : Fin d) (h : Mark E e r (W s) i=true) : Solo W s i := by
    obtain ⟨a,b⟩ := (marked E e r (W s) i).mp h
    exact b.elim (alone (p i a)) (alone (q i a))
  intro s i j n a b y
  apply Classical.byContradiction
  intro z
  have t : TagBlock.Link W g s i j := ⟨n,single s i a,single s j b,y,z⟩
  have x := ((marked E e r (W s) i).mp a).1
  exact not_end f ⟨e i,r i,m i x,p i x,q i x⟩ (TagSymmetry.ends c t).1

theorem strict {W : Atlas d} {g : Tables d} (c : Exact W g)
    (f : Full W) (p : Regime W) : 2^d<bill g := by
  obtain ⟨_,_,_,v,m,a,b⟩ := separate p
  exact BalanceRare.strict c v m (affine c f m a b)

end Ternary.BalanceMixed
