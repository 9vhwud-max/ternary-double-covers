import Ternary.WekaBurst

/-! The proper-descendant assumption controls every full assignment when only nonpoints are tested. -/
namespace Ternary.Parrotbill
open Lower Chart
set_option maxHeartbeats 3010000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
open Broadbill Fernbird Songlark
/-- A closed choice of named coordinates; no ordering on the rest. -/
structure Block (A : List (Box d)) (f : Fin n → Fin d) : Prop where
  pos : 0<n
  inj : ∀ i j, f i=f j → i=j
  closed : ∀ i k, Weka.Spoke A (f i) k → ∃ j, f j=k

structure Region (f : Fin n → Fin d) (A M : List (Box d)) : Prop where
  block : Block A f
  even : FlareCut.Balanced A
  below : Weka.Below A
  tests : CheckAt A M 1

theorem fits_region (q : Region f A M) : n≤d := by
  have r := width ((injective_map f q.block.inj _).mpr (List.nodup_finRange n))
  simpa using r

theorem guarded (q : Region f A M) (s : Valid X) (w : X.length=n) :
    Weka.Guard A (relabel f X) := by
  refine ⟨q.even,q.below,?_,?_⟩
  · intro e
    have z := congrArg List.length e
    rw [relabel_len,List.length_nil] at z
    have := q.block.pos
    omega
  intro i b k a g
  obtain ⟨⟨j,_⟩,_,e⟩ := relabel_mem.mp b
  have m : f j=i := congrArg Prod.fst e
  rw [←m] at g
  obtain ⟨t,z⟩ := q.block.closed j _ g
  exact (Fishowl.complete_free s w f k).mp a t z

theorem external (q : Region f A M) {Y : Path (Fin d)} :
    Safe A M Y := by
  rintro x ⟨k,_,v⟩
  exact q.tests x (.inr ⟨k,v⟩)

theorem agrees (q : Region f A M) (r : Trogon.Starred X) :
    Matched A M (relabel f X) := by
  obtain ⟨i,t⟩ := r
  intro x e
  exact q.tests x (.inr ⟨f i,e _ (relabel_mem.mpr ⟨(i,none),t,rfl⟩)⟩)

theorem leaf_price (q : Region f A M) (s : Valid X) (w : X.length=n) :
    2^(d-X.length)≤Songlark.weight f A M X := by
  have z := (Weka.price (valid_relabel q.block.inj s) (guarded q s w) (external q)).1
  rw [relabel_len,mass_relabel,mass_relabel] at z
  unfold Songlark.weight
  rw [show n-X.length=0 by omega,Nat.pow_zero]
  omega

end Ternary.Parrotbill
