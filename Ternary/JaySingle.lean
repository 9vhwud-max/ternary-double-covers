import Ternary.JayCore

/-! A target receives at least three singletons. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Separate (A : List (Box d)) (R : Fin d → Prop) (i : Fin d) :=
  ∀ b∈A, (∃ v, axis b i=.one v) → ∀ j, R j → j≠i → ¬∃ w, axis b j=.one w

theorem pure_of_separate (q : Separate L (Solo L) i) : Pairs (singles L i) := by
  rintro j ⟨z,hz,w,hw⟩
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hz
  obtain ⟨hn,rfl⟩ := List.mem_replicate.mp hm
  have hs : ∃ u, axis b i=.one u := by
    unfold HaloAxis.flag at hn
    cases e : axis b i with
    | one u => exact ⟨u,rfl⟩
    | omitOne u => rw [e,show DawnMix.size (.omitOne u)=2 from side_mass _] at hn;omega
  have he : ∃ t, axis b (old i j)=.one t := ⟨w,by rw [←old_box];exact hw⟩
  exact q _ hb hs _ ⟨_,hb,he⟩ (old_ne i j) he

theorem input_three (u : Tri A k) : 3≤A.length := by
  obtain ⟨b,hb,eb⟩ := u 0
  obtain ⟨c,hc,ec⟩ := u 1
  obtain ⟨a,ha,ea⟩ := u 2
  have p : [a,b,c].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.nodup_nil,
      List.not_mem_nil,not_false_eq_true,and_true,not_or]
    grind
  apply p.length_le_of_subset
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

theorem three_singles {x : Fin (d+1)} (t : Joint L x i) : 3≤singlesAt L i := by
  obtain ⟨j,rfl⟩ := old_onto i x (joint_ne t)
  have u := input_three (reverse_tri t)
  rw [LimeProfile.singles] at u
  exact u

end Ternary.Jay
