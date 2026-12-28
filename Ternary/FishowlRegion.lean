import Ternary.GoawaybirdFirst

/-! Closed sets with ranked complements and a floor on the complete assignment price. -/
namespace Ternary.Fishowl
open Lower Chart
set_option maxHeartbeats 2900000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
open Broadbill Fernbird Songlark
def Away (f : Fin n → Fin d) (k : Fin d) := ∀ i, f i≠k

structure Region (f : Fin n → Fin d) (A M : List (Box d)) : Prop where
  inj : ∀ i j, f i=f j → i=j
  closed : ∀ i k, Joint A (f i) k → ∃ j, f j=k
  ranks : ∃ t, Plan A (fun k => Solo A k ∧ Away f k) t
  even : FlareCut.Balanced A
  fills : Fills A M

theorem fits_region (q : Region f A M) : n≤d := by
  have r := width ((injective_map f q.inj _).mpr (List.nodup_finRange n))
  simpa using r

theorem complete_free (s : Valid X) (w : X.length=n) (f : Fin n → Fin d) (i : Fin d) :
    Free (relabel f X) i ↔ Away f i := by
  unfold Free Away
  rw [relabel_axes]
  constructor
  · intro a j t
    apply a
    refine List.mem_map.mpr ⟨j,?_,t⟩
    apply Classical.byContradiction
    intro h
    have e := length_le (valid_more s (show Free X j from h) none)
    simp only [List.length_cons] at e
    omega
  intro a m
  obtain ⟨k,_,e⟩ := List.mem_map.mp m
  exact a k e

theorem sealed (q : Region f A M) (s : Valid X) (w : X.length=n) :
    Sealed A (relabel f X) := by
  refine ⟨q.even,?_,?_⟩
  · intro i b k a g
    unfold Free at b
    rw [relabel_axes] at b
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (Classical.byContradiction b)
    obtain ⟨t,z⟩ := q.closed j _ g
    exact (complete_free s w f k).mp a t z
  have y : SpareAxes A (relabel f X)=(fun k => Solo A k ∧ Away f k) := by
    funext k
    apply propext
    exact and_congr_right fun _ => complete_free s w f k
  rw [y]
  exact q.ranks

theorem leaf_price (q : Region f A M) (s : Valid X) (w : X.length=n) :
    2^(d-X.length)≤Songlark.weight f A M X := by
  have r := sealed q s w
  have z := (Broadbill.funded (valid_relabel q.inj s) r (M:=M)
    (fun x _ _ => q.fills x)).1
  rw [relabel_len,mass_relabel,mass_relabel] at z
  unfold Songlark.weight
  rw [show n-X.length=0 by omega,Nat.pow_zero]
  omega

end Ternary.Fishowl
