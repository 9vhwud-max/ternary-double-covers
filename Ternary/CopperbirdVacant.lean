import Ternary.CopperbirdWidth

/-! The centre of a five-occurrence star-lit square is unmarked. -/
namespace Ternary.Copperbird
open Lower Chart
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

open Meadowlark
variable {d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
theorem rigid_one (A : List (Box 1)) (h : StarLit A) (n : A.length=2) :
    ∀ x ∈ A, pairs x=0 := by
  have p := one_price h
  have t : total A (fun x => if pairs x=0 then 3 else 2) ≤
      total A (fun _ => 3) := total_le _ _ _ (by intro x _;split <;> omega)
  rw [total_const] at t
  suffices ∀ B : List (Box 1),
      3*B.length ≤ total B (fun x => if pairs x=0 then 3 else 2) →
        ∀ x ∈ B, pairs x=0 from this A (by omega)
  intro B
  induction B with
  | nil => simp
  | cons x B ih =>
    have r := total_le B (fun x => if pairs x=0 then 3 else 2) (fun _ => 3)
      (by intro y _;split <;> omega)
    rw [total_const] at r
    simp only [List.length_cons,total_cons,List.mem_cons]
    split
    · intro z y a
      rcases a with rfl|a
      · assumption
      exact ih (by omega) _ a
    · omega

theorem twin_width {L : List (Box 2)} (h : StarLit L) (m : L.length=5) (i : Fin 2) :
    7≤width L i := by
  apply Classical.byContradiction
  intro e
  have r {x : Box 2} (l : x∈L) := aligned (b:=2) (k:=0) (fun _ => one) rigid_one h
    (i:=i) (by omega) l
  have t := Nat.le_trans (two_price h) (total_le _ _
    (fun x => 2+(1+isPair (axis x i))) (by
      intro x z
      rw [r z]
      split <;> omega))
  rw [total_plus,total_const] at t
  change 18 ≤ 2*L.length+width L i at t
  omega

def centre : Window 2 := (none,none,())

theorem budget (L : List (Box 2)) :
    width L 0+width L 1+total L (fun x => if pairs x=1 then 4 else 3)
      +2*(units L centre).length=7*L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have v : (1+isPair (axis x 0))+(1+isPair (axis x 1))+
        (if pairs x=1 then 4 else 3)+2*(if vol centre x=1 then 1 else 0)=7 := by
      rcases x with ⟨a,b,⟨⟩⟩
      cases a <;> cases b <;>
        simp [centre,axis,isPair,pairs,vol,show ∀ s, overlap none s=1+isPair s from side_mass] <;> first | rfl | exact fun _ => rfl
    simp only [width,units,total_cons,List.length_cons,List.filter_cons,decide_eq_true_eq] at ih ⊢
    by_cases u : vol centre x=1
    · simp only [u,ite_true,List.length_cons] at v ⊢
      omega
    simp only [u,ite_false] at v ⊢
    omega

theorem vacant {L : List (Box 2)} (h : StarLit L) (m : L.length=5) :
    units L centre=[] := by
  have a := twin_width h m 0
  have b := twin_width h m 1
  have c := two_price h
  have p := section_even h centre
  have q := budget L
  rw [← List.length_eq_zero_iff]
  omega

end Ternary.Copperbird
