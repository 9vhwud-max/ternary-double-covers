import Ternary.KeaCommon

/-! Two tricoloured axes exhaust the variation of a balanced four-list. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem rigid_four (p : FlareCut.Balanced A) (s : A.length≤4)
    (u : Tri A j) (v : Tri A k) (e : j≠k) :
    Paired A j ∧ ∀ z, z≠j → z≠k → Flat A z := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    obtain ⟨B,C,t,len,w⟩ := cut p (by omega) v
    have := t.order
    have := t.two
    have lb : B.length≤2 := by omega
    have lc : C.length≤3 := by omega
    have b (a) : Flat B a := short_flat t.left lb a
    obtain ⟨l,rfl⟩ := old_onto k j e
    have g := tri_right t (b _) (span_tri w u)
    constructor
    · exact span_pair w (paired_right t (b _) (paired_three lc g))
    intro z hj hk
    obtain ⟨a,rfl⟩ := old_onto k z hk
    have ne : a≠l := fun y => hj (by rw [y])
    exact span_flat w (flat_join t (b _) (varying_three t.right lc (not_flat g) ne))

variable {B : List (Box d)}

theorem split_three (r : Team A B) (a : A.length≤3) (b : B.length≤3)
    (u : Tri (A++B) j) (v : Tri (A++B) k) (e : j≠k) :
    Paired (A++B) j ∧ ∀ z, z≠j → z≠k → Flat (A++B) z := by
  have x {l m} : ¬Flat A l → m≠l → Flat A m := varying_three r.left a
  have y {l m} : ¬Flat B l → m≠l → Flat B m := varying_three r.right b
  by_cases h : Flat A j
  · have g := tri_right r h u
    have t := tri_left r (y (not_flat g) e.symm) v
    refine ⟨paired_right r h (paired_three b g),?_⟩
    intro z hj hk
    exact flat_join r (x (not_flat t) hk) (y (not_flat g) hj)
  have t := tri_right r (x h e.symm) v
  have b' := y (not_flat t) e
  have g := tri_left r b' u
  refine ⟨paired_left r b' (paired_three a g),?_⟩
  intro z hj hk
  exact flat_join r (x h hj) (y (not_flat t) hk)

end Ternary.Kea
