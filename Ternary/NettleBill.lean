import Ternary.NettleSweep
import Ternary.NettleBands
import Ternary.NettleTransverse

/-! The modular four-axis price, with no upper bound on point multiplicities. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 5600000
set_option maxRecDepth 4096

private theorem complete_scan {a b c t z : Nat} (h : (a,b,c,t,z) ∈ bands) :
    scan a b c t z = true := by
  simp only [bands,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact scan_0_3_6_6_7
  · exact scan_0_3_6_7_6
  · exact scan_0_3_6_8_5
  · exact scan_0_3_6_9_4
  · exact scan_0_3_7_5_7
  · exact scan_0_3_7_6_6
  · exact scan_0_3_7_7_5
  · exact scan_0_3_8_4_7
  · exact scan_0_3_8_5_6
  · exact scan_0_3_9_2_8
  · exact scan_0_3_9_3_7
  · exact scan_0_3_10_1_8
  · exact scan_0_5_2_9_6
  · exact scan_0_5_2_10_5
  · exact scan_0_5_3_8_6
  · exact scan_0_5_4_6_7
  · exact scan_2_0_8_6_6
  · exact scan_2_0_8_7_5
  · exact scan_2_0_9_4_7
  · exact scan_2_0_9_5_6
  · exact scan_2_0_10_3_7
  · exact scan_2_2_4_8_6

theorem at22 : ∀ L, Problem L → 9786 ≤ due (table L) := by
  apply reorder (fun x => 9786 ≤ due x)
  · intro L hl ord
    apply Nat.le_of_not_gt
    intro loss
    obtain ⟨over,short⟩ := narrow22 ((mass_table L).trans hl.2) (layers hl.1) loss
    have bad : ¬Double L := by
      intro good
      have := volume_table good
      simp only [vol4,P0] at this over
      omega
    exact impossible hl.1 (scan_use (complete_scan short) ord (test4 hl.1)
      (wide_ok hl.1 hl.2 bad) (ones hl.1) (checks hl.1 bad) (check_ok hl.1))
  all_goals
    intro x t
    simp only [due,pay4,swap0,swap1,swap2,c40,c41,c42,c43,c44,P0] at t ⊢
    omega

def tariff : Nat → Nat
  | 0 => 613
  | 1 => 566
  | 2 => 472
  | 3 => 414
  | _ => 368

theorem bill (L : List (Box 4)) (h : Modular L) :
    9786 ≤ total L (fun b => tariff (pairs b)) := by
  rw [rank_table L tariff]
  suffices 9786 ≤ due (table L) by
    simp only [due,pay4,tariff,P0] at this ⊢
    omega
  have fl := Active.Modular.four h
  by_cases e : L.length = 21
  · obtain ⟨a,b,c,t,z⟩ := optimal_ranks h e
    rw [due,a,b,c,t,z]
    decide
  by_cases u : L.length = 22
  · exact at22 _ ⟨h,u⟩
  apply large (layers h)
  change 23 ≤ mass4 (table L)
  rw [mass_table]
  omega

end Ternary.Nettle
