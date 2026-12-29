import Ternary.CopperbirdVacant

/-! A pressured corner excludes every rank-two member at size five. -/
namespace Ternary.Copperbird
open Lower Chart
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

open Meadowlark
variable {d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
theorem blocks (L : List (Box 2)) (i j : Fin 2) (ne : i≠j) :
    width L j+(edges L centre i).length≤2*L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih =>
    have key : vol centre x=2 ∧ isPair (axis x i)=1 → isPair (axis x j)=0 := by
      rcases x with ⟨left,right,⟨⟩⟩
      rcases (show i=0 ∧ j=1 ∨ i=1 ∧ j=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp only [show axis (α:=Side) (n:=2) (left,right,()) 0=left from rfl,
          show axis (α:=Side) (n:=2) (left,right,()) 1=right from rfl] <;>
        cases left <;> cases right <;>
        simp [centre,isPair,vol,show ∀ s, overlap none s=1+isPair s from side_mass]
    have cap : isPair (axis x j) ≤ 1 := by cases axis x j <;> simp [isPair]
    simp only [width,edges,total_cons,List.length_cons,List.filter_cons,decide_eq_true_eq] at ih ⊢
    split
    · rw [List.length_cons]
      have := key (by assumption)
      omega
    omega

theorem narrow {L : List (Box 2)} (h : StarLit L) (m : L.length=5) :
    ∃ j, width L j≤7 := by
  have v := vacant h m
  obtain ⟨i,e,o⟩ := Meadowlark.odd h centre (by decide +kernel) v
  have t := degree_bounds _ _ (edge_pair L centre i) (degrees h centre v i e) o 0
  obtain ⟨j,g⟩ := (by decide : ∀ i : Fin 2, ∃ j, i≠j) i
  have := blocks L i j g
  exact ⟨j,by omega⟩

theorem rigid_two (L : List (Box 2)) (h : StarLit L) (m : L.length=5) :
    ∀ x ∈ L, pairs x=1 := by
  obtain ⟨i,u⟩ := narrow h m
  intro x a
  have q : pairs x≠2 := by
    intro e
    have := full_width (b:=2) (k:=0) (fun _ => one) rigid_one
      (by decide) h a e i
    omega
  have e : pairs x≠0 := by
    intro z
    have t : vol centre x=1 := by
      rcases x with ⟨left,right,⟨⟩⟩
      cases left <;> cases right <;>
        simp [pairs,centre,vol,show ∀ s, overlap none s=1+isPair s from side_mass,isPair] at z ⊢
    have r : x ∈ units L centre := List.mem_filter.mpr ⟨a,by simp [t]⟩
    rw [vacant h m] at r
    contradiction
  have := pairs_le x
  omega

end Ternary.Copperbird
