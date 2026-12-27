import Ternary.JayCount

/-! A balanced triple has at most one tricoloured direction. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem tri_inj_3 {b c : Box d} (s : A.length≤3) (m : Tri A k)
    (hb : b∈A) (hc : c∈A) (e : axis b k=axis c k) : b=c := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,v,n,hu,hv⟩ := other_sides (axis b k)
  obtain ⟨r,hr,er⟩ := m u
  obtain ⟨t,ht,et⟩ := m v
  have p : [b,c,r,t].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.nodup_nil,
      List.not_mem_nil,not_false_eq_true,and_true,not_or]
    grind
  have h : [b,c,r,t] ⊆ A := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have a := p.length_le_of_subset h
  change 4≤_ at a
  omega

theorem one_input (p : FlareCut.Balanced A) (s : A.length≤3) (u : Tri A j)
    (v : Tri A k) : j=k := by
  apply Classical.byContradiction
  intro e
  obtain ⟨b,hb,c,hc,ne,f⟩ := change_of_tri p (by omega) u
  have := tri_inj_3 s v hb hc (f k (Ne.symm e))
  exact ne (by rw [this])

theorem all_three (p : FlareCut.Balanced A) (s : A.length≤3) (h : ∀ i, Tri A i) :
    d≤1 := by
  apply Nat.le_of_not_gt
  intro e
  have q := one_input p s (h ⟨0,by omega⟩) (h ⟨1,by omega⟩)
  have := congrArg Fin.val q
  contradiction

end Ternary.Jay
