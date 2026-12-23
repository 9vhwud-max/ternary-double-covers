import Ternary.NettleGates

/-! Propagating the cost of a non-exact child through two blank cuts. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {d : Nat}

theorem blank_width (A : List (Box (d+1))) (i : Fin (d+1)) :
    sum3 (fun v => (restrictList A i v).length) + C A 0 + C A 1 ≤
      2*A.length + Xi A i := by
  have e (B : List (Box d)) : B.length = total B (fun _ => 1) := by
    rw [total_const,Nat.one_mul]
  rw [show 2*A.length = total A (fun _ => 2) by rw [total_const]]
  simp only [sum3,e,restrict_total,Nat.mul_one,C,Xi,← total_plus,side_mass]
  apply total_le
  intro x _
  rw [pairs_shrink x i]
  cases axis x i <;> simp [isPair] <;> grind

theorem line {A : List (Box 1)} (h : Modular A) :
    3 ≤ A.length ∧ (¬Double A → 6 ≤ A.length) := by
  constructor
  · have hb := Active.Modular.volume h
    have hu : total A (fun x => 2^pairs x) ≤ 2*A.length := by
      rw [show 2*A.length = total A (fun _ => 2) by rw [total_const]]
      apply total_le
      intro x _
      have := pairs_le x
      rcases (show pairs x=0 ∨ pairs x=1 by omega) with e|e <;> rw [e] <;> decide
    omega
  · intro bad
    obtain ⟨v,hv⟩ := child_extra h bad 0
    let B := restrictList A 0 v
    have hm : Modular B := Active.Modular.restrict h 0 v
    have hg : B.length % 4 = 2 := by
      have q : total B (fun _ => 1) % 4 = 2 := residue hm
      rwa [total_const,Nat.one_mul] at q
    have neq : B.length ≠ 2 := by
      intro e
      apply hv
      apply at_min hm
      change total B (fun _ => 1) = 2
      rwa [total_const,Nat.one_mul]
    have le : B.length ≤ A.length := by
      change (restrictList A 0 v).length ≤ A.length
      rw [← Nat.one_mul (restrictList A 0 v).length,← Nat.one_mul A.length,
        ← total_const,← total_const,restrict_total]
      apply total_le
      intro x _
      cases axis x (0 : Fin 1) <;> simp [Side.hit] <;> split <;> omega
    omega

theorem surface {A : List (Box 2)} (h : Modular A) (a : C A 0 = 0) :
    6 ≤ A.length ∧ (¬Double A → 8 ≤ A.length) := by
  have hv := Active.Modular.volume h
  have hu : total A (fun x => 2^pairs x) + 2*C A 1 ≤ 4*A.length := by
    rw [show 4*A.length = total A (fun _ => 4) by rw [total_const]]
    unfold C
    rw [← total_scale,← total_plus]
    apply total_le
    intro x _
    have := pairs_le x
    rcases (show pairs x=0 ∨ pairs x=1 ∨ pairs x=2 by omega) with e|e|e <;>
      rw [e] <;> decide
  have eq : Xi A 0 + Xi A 1 = C A 1 := by
    rw [← sum_Xi,← Nat.add_zero (Xi A 1)]
    rfl
  have n := not_one h a 0
  have t := not_one h a 1
  have lo := Mallow.low h
  refine ⟨by omega,?_⟩
  intro bad
  have rv := residue h
  have ne : total A (fun x => 2^pairs x) ≠ 18 := fun e => bad (at_min h e)
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨i,e⟩ : ∃ i, Xi A i = 0 := by
    rcases (show Xi A 0=0 ∨ Xi A 1=0 by omega) with f|f
    · exact ⟨0,f⟩
    · exact ⟨1,f⟩
  obtain ⟨v,hv'⟩ := child_extra h bad i
  have one (w : Fin 3) := line (Active.Modular.restrict h i w)
  have := (one v).2 hv'
  have := (one 0).1; have := (one 1).1; have := (one 2).1
  have u := blank_width A i
  simp only [sum3] at u
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem no_five {A : List (Box 3)} (h : Modular A) (bad : ¬Double A)
    (m : wt (raw3 A) = 12) (a : c30 (raw3 A) = 0) : c31 (raw3 A) ≠ 5 := by
  intro b
  rw [wt_raw] at m
  rw [raw_view] at a b
  change C A 0 = 0 at a
  change Xi A 0 + Xi A 1 + Xi A 2 = 5 at b
  have c : C A 1 = 5 := by
    rw [← sum_Xi,sum_frame (show Wren.Frame 0 1 2 from by unfold Wren.Frame; decide)]
    exact b
  have := not_one h a 0; have := not_one h a 1; have := not_one h a 2
  obtain ⟨i,e⟩ : ∃ i, Xi A i = 0 := by
    rcases (show Xi A 0=0 ∨ Xi A 1=0 ∨ Xi A 2=0 by omega) with f|f|f
    · exact ⟨0,f⟩
    · exact ⟨1,f⟩
    · exact ⟨2,f⟩
  obtain ⟨v,hv⟩ := child_extra h bad i
  have lower (w : Fin 3) := surface (Active.Modular.restrict h i w)
    (by have := one_cut A i w; omega)
  have := (lower v).2 hv
  have := (lower 0).1; have := (lower 1).1; have := (lower 2).1
  have u := blank_width A i
  simp only [sum3] at u
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

end Ternary.Nettle
