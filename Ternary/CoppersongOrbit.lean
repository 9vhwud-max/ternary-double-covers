import Ternary.CoppersongSpike

/-! The multiplicities of the one-exception orbit. -/
namespace Ternary.Coppersong
open Cycle Lift
set_option maxHeartbeats 6800000
set_option maxRecDepth 6806

open Rustywing Amberwing Waterdove
variable {d : Nat}

def Orbit (t : Side) (d : Nat) (b : Tile) :=
  b.length=d ∧ b.count (.one 0)+1=d ∧ b.count t=1

instance (t : Side) (d : Nat) (b : Tile) : Decidable (Orbit t d b) := by
  unfold Orbit; infer_instance

theorem orbit {t : Side} (v : t≠.one 0) (d : Nat) (b : Tile) :
    (rows (spike t d)).count b = if Orbit t d b then 1 else 0 := by
  induction d generalizing b with
  | zero =>
    have n : ¬Orbit t 0 b := by unfold Orbit; omega
    rw [ite_eq_right n]
    rfl
  | succ d ih =>
    cases b with
    | nil =>
      have p : [] ∉ rows (spike t (d+1)) := by
        intro h
        obtain ⟨a,_,e⟩ := List.mem_map.mp h
        have u := length a
        rw [e] at u
        cases u
      rw [List.count_eq_zero_of_not_mem p]
      simp [Orbit]
    | cons s b =>
      rw [spike,show rows (front (.one 0) (spike t d) ++ front t (solid (.one 0) d)) =
          rows (front (.one 0) (spike t d)) ++ rows (front t (solid (.one 0) d)) by
            simp only [rows,List.map_append],List.count_append,above,above,ih,zero_count]
      have p := two_counts v b
      by_cases k : s=Side.one 0
      · subst s; simp [Orbit,Ne.symm v,v]
      by_cases m : s=t
      · subst s; simp [Orbit,Ne.symm v,v]
        split <;> split <;> omega
      simp [Orbit,k,m,Ne.symm k,Ne.symm m]
      omega

theorem permuted {t : Side} (v : t≠.one 0) (d : Nat) : Symmetric (rows (spike t d)) := by
  intro x y w
  have k := census x
  have j := census y
  simp only [rank,tri,ones,pairs,w] at k
  simp only [rank,tri,ones,pairs] at j
  have l := k.symm.trans j
  rw [orbit v,orbit v]
  simp only [Orbit,l,w]

end Ternary.Coppersong
