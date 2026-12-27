import Ternary.IcterineCollision

/-! Two inputs at most into a direction with at most four singletons. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem few_inputs (p : FlareCut.Balanced A) {z : Fin d} (s : singlesAt A z≤4)
    (a b c : Fin d) (ea : Joint A a z) (eb : Joint A b z) (ec : Joint A c z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : False := by
  cases d with
  | zero => exact Fin.elim0 z
  | succ d =>
    obtain ⟨u,rfl⟩ := old_onto z a (joint_ne ea)
    obtain ⟨v,rfl⟩ := old_onto z b (joint_ne eb)
    obtain ⟨w,rfl⟩ := old_onto z c (joint_ne ec)
    have hl : (singles A z).length≤4 := by rw [LimeProfile.singles]; exact s
    exact no_three (LimeFree.evenSingles p z) hl (reverse_tri ea) (reverse_tri eb)
      (reverse_tri ec) (fun h => ab (by rw [h])) (fun h => ac (by rw [h]))
      (fun h => bc (by rw [h]))

def Cap (A : List (Box d)) := ∀ i, Rich A i → singlesAt A i≤4

theorem cap_child (c : Child L i A) (q : Cap L) : Cap A := by
  intro j e
  refine Nat.le_trans ?_ (q _ (rich_old c e))
  simpa only [singlesAt,old_box] using c.prices (fun a => Hawfinch.unit (axis a j))

theorem col_bound (p : FlareCut.Balanced A) {z : Fin d} (s : singlesAt A z≤4)
    {T : List (Fin d)} (n : T.Nodup) (adj : ∀ a∈T, Joint A a z) : T.length≤2 := by
  match T with
  | [] | [_] | [_,_] => simp
  | a::b::c::U =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at n
    exact False.elim (few_inputs p s _ _ _ (adj a (by simp)) (adj b (by simp))
      (adj c (by simp)) n.1.1 n.1.2.1 n.2.1.1)

end Ternary.Icterine
