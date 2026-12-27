import Ternary.KeaInside

/-! At most three sources, with rigidity for every saturated target. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem four_in {a b c t : Fin d} (p : FlareCut.Balanced A) (s : singlesAt A j≤5)
    (ga : Joint A a j) (gb : Joint A b j) (gc : Joint A c j) (gt : Joint A t j)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (at' : a≠t) (bt : b≠t) (ct : c≠t) : False := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    obtain ⟨a',rfl⟩ := old_onto j a (joint_ne ga)
    obtain ⟨b',rfl⟩ := old_onto j b (joint_ne gb)
    obtain ⟨c',rfl⟩ := old_onto j c (joint_ne gc)
    obtain ⟨t',rfl⟩ := old_onto j t (joint_ne gt)
    have l : (singles A j).length≤5 := by rw [LimeProfile.singles];exact s
    exact no_four (LimeFree.evenSingles p j) l (reverse_tri ga) (reverse_tri gb)
      (reverse_tri gc) (reverse_tri gt) (fun h => ab (by rw [h])) (fun h => ac (by rw [h]))
      (fun h => bc (by rw [h])) (fun h => at' (by rw [h]))
      (fun h => bt (by rw [h])) (fun h => ct (by rw [h]))

theorem bound_inputs (p : FlareCut.Balanced A) (s : singlesAt A j≤5)
    {T : List (Fin d)} (n : T.Nodup) (h : ∀ x∈T, Joint A x j) : T.length≤3 := by
  match T with
  | [] | [_] | [_,_] | [_,_,_] => simp
  | a::b::c::t::V =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at n
    exact False.elim (four_in p s (h a (by simp)) (h b (by simp)) (h c (by simp))
      (h t (by simp)) n.1.1 n.1.2.1 n.2.1.1 n.1.2.2.1 n.2.1.2.1 n.2.2.1.1)

theorem saturated (p : FlareCut.Balanced A) (s : singlesAt A j≤5)
    {T : List (Fin d)} (n : T.Nodup) (h : ∀ x∈T, Joint A x j) (l : T.length=3)
    (e : j≠k) {t : Box d} (ht : t∈A) (tj : ∃ r, axis t j=.one r)
    (tk : ∃ r, axis t k=.one r) : ∃ x∈T, Joint A x j ∧ Inside A j k := by
  match T with
  | [] | [_] | [_,_] => simp at l
  | a::b::c::V =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at n
    exact ⟨a,by simp,h a (by simp),three_in p s (h a (by simp)) (h b (by simp))
      (h c (by simp)) n.1.1 n.1.2.1 n.2.1.1 e ht tj tk⟩

end Ternary.Kea
