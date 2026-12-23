import Ternary.MallowLoop

/-! All fifteen non-exact rank candidates are rejected. The search is checked by the Lean kernel. -/
namespace Ternary.Mallow
open Lower Chart Joint Support Xylem Wren
open Active (Modular)
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def options : List (Nat × Nat × Nat × Nat × Nat) := [
  (0,3,6,6,6), (0,3,6,7,5), (0,3,7,5,6), (0,3,8,4,6),
  (0,3,9,2,7), (0,3,10,1,7), (0,5,2,9,5), (0,5,3,8,5),
  (0,5,4,6,6), (0,5,5,5,6), (0,5,7,2,7), (0,7,0,9,5),
  (0,7,2,6,6), (2,0,9,4,6), (2,2,4,8,5)]

private def testBands : Bool :=
  upto (fun a => upto (fun b => upto (fun c => upto (fun t =>
    let z := 21-a-b-c-t
    if 162 < a+2*b+4*c+8*t+16*z ∧ (a+2*b)%4 = 2 ∧
        6 ≤ 3*a+2*b ∧ 12 ≤ 2*a+2*b+c ∧ 54 ≤ 3*a+4*b+4*c+3*t ∧
        52 ≤ b+2*c+3*t+4*z then decide ((a,b,c,t,z) ∈ options) else true)
    (21-a-b-c)) (21-a-b)) (21-a)) 8

theorem narrow {a b c t z : Nat} (h : band a b c t z) :
    (a,b,c,t,z) ∈ options := by
  obtain ⟨m,s,l,u,v,w,r⟩ := h
  have q : testBands = true := by decide +kernel
  unfold testBands at q
  have a1 := upto_use (v:=a) q (by omega)
  have a2 := upto_use (v:=b) a1 (by omega)
  have a3 := upto_use (v:=c) a2 (by omega)
  have a4 := upto_use (v:=t) a3 (by omega)
  simpa only [show 21-a-b-c-t=z by omega,s,l,u,v,w,r,and_self,ite_true,
    decide_eq_true_eq] using a4

private theorem case_0_3_6_6_6 : sweep4 0 3 6 6 6 = true := by decide +kernel

private theorem case_0_3_6_7_5 : sweep4 0 3 6 7 5 = true := by decide +kernel

private theorem case_0_3_7_5_6 : sweep4 0 3 7 5 6 = true := by decide +kernel

private theorem case_0_3_8_4_6 : sweep4 0 3 8 4 6 = true := by decide +kernel

private theorem case_0_3_9_2_7 : sweep4 0 3 9 2 7 = true := by decide +kernel

private theorem case_0_3_10_1_7 : sweep4 0 3 10 1 7 = true := by decide +kernel

private theorem case_0_5_2_9_5 : sweep4 0 5 2 9 5 = true := by decide +kernel

private theorem case_0_5_3_8_5 : sweep4 0 5 3 8 5 = true := by decide +kernel

private theorem case_0_5_4_6_6 : sweep4 0 5 4 6 6 = true := by decide +kernel

private theorem case_0_5_5_5_6 : sweep4 0 5 5 5 6 = true := by decide +kernel

private theorem case_0_5_7_2_7 : sweep4 0 5 7 2 7 = true := by decide +kernel

private theorem case_0_7_0_9_5 : sweep4 0 7 0 9 5 = true := by decide +kernel

private theorem case_0_7_2_6_6 : sweep4 0 7 2 6 6 = true := by decide +kernel

private theorem case_2_0_9_4_6 : sweep4 2 0 9 4 6 = true := by decide +kernel

private theorem case_2_2_4_8_5 : sweep4 2 2 4 8 5 = true := by decide +kernel

theorem clear_all {a b c t z : Nat} (h : band a b c t z) :
    sweep4 a b c t z = true := by
  have q := narrow h
  simp only [options,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at q
  rcases q with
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
  · exact case_0_3_6_6_6
  · exact case_0_3_6_7_5
  · exact case_0_3_7_5_6
  · exact case_0_3_8_4_6
  · exact case_0_3_9_2_7
  · exact case_0_3_10_1_7
  · exact case_0_5_2_9_5
  · exact case_0_5_3_8_5
  · exact case_0_5_4_6_6
  · exact case_0_5_5_5_6
  · exact case_0_5_7_2_7
  · exact case_0_7_0_9_5
  · exact case_0_7_2_6_6
  · exact case_2_0_9_4_6
  · exact case_2_2_4_8_5

theorem four_exact {L : List (Box 4)} (h : Modular L) (n : L.length = 21) : Double L := by
  have go : ∀ A, Holds21 A → vol4 (table A) = 162 := by
    apply order21 (fun x => vol4 x = 162)
    · intro A hh ord
      by_cases e : Double A
      · exact volume_table e
      have p := checks hh.1 e
      exact False.elim (sweep4_use (clear_all (necessary hh.1 hh.2 e)) ord
        (fast p) (width_data hh.1 hh.2 e) (ones hh.1) p)
    all_goals
      intro x t
      simp only [vol4,swap0,swap1,swap2,c40,c41,c42,c43,c44,P0] at t ⊢
      omega
  apply at_min h
  rw [rank_table L (fun n => 2^n)]
  have hv := go L ⟨h,n⟩
  simp only [vol4,Nat.pow_zero,Nat.mul_one,Nat.reducePow,Nat.reduceMul,P0] at hv ⊢
  omega

end Ternary.Mallow
