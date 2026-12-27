import Ternary.LyrebirdCount

/-! A linear indegree bound with class containment at equality. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem incoming_bound {T : List (Fin d)} (p : FlareCut.Balanced A) (s : Solo A j)
    (n : T.Nodup) (h : ∀ t∈T, Sends A t j) : T.length+2≤singlesAt A j := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have u := prevs_le n h
    have t := budget (LimeFree.evenSingles p j) (List.length_pos_iff.mpr (single_live s))
    rw [LimeProfile.singles] at t
    change _ ≤ singlesAt A j at t
    omega

theorem at_limit {T : List (Fin d)} (p : FlareCut.Balanced A)
    (n : T.Nodup) (h : ∀ t∈T, Sends A t j) (e : singlesAt A j≤T.length+2)
    (g : j≠k) {t : Box d} (ht : t∈A) (tj : ∃ r, axis t j=.one r)
    (tk : ∃ r, axis t k=.one r) : Inside A j k := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    obtain ⟨k',rfl⟩ := old_onto j k g.symm
    have m : Solo A j := ⟨t,ht,tj⟩
    obtain ⟨r,q⟩ := tj
    obtain ⟨u,hu⟩ := tk
    have b : (singles A j).length≤score (singles A j)+2 := by
      have y : (singles A j).length=singlesAt A j := LimeProfile.singles A j
      have := prevs_le n h
      omega
    have x := free_mem ht q
    have z : Solo (singles A j) k' := ⟨_,x,u,by rw [old_box];exact hu⟩
    have f := rigid (LimeFree.evenSingles p j) (List.length_pos_iff.mpr (single_live m)) b z
    rintro a ha ⟨v,hv⟩
    have a' := f _ (free_mem ha hv) _ x
    rw [old_box,old_box] at a'
    exact ⟨u,a'.trans hu⟩

theorem active_loss {x : Window d} (h : Paid L U (KiteFace.star i x))
    (e : ¬Paid (singles L i) (singles U i) x)
    (a : axis x j=none) : Sends L i (old i j) :=
  ⟨(old_ne i j).symm,KiteFace.star i x,charge_loss h e,(old_window x i _ j).trans a⟩

end Ternary.Lyrebird
