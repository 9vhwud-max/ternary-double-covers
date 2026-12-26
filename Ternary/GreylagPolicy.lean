import Ternary.GreylagBranch

/-! The star branch can restart after a relaxed test. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

def Eligible (δ : Nat) (w : Window j) := δ=0 ∨ 0<Fulmar.stars w

def Test (A : List (List (Box j))) (M : List (Box j)) (δ : Nat) :=
  ∀ w, Eligible δ w →
    1 ≤ total A (fun C => bit C w) + total M (mark w)

variable {V : List (List (Box (j+1)))} {P : List (Box (j+1))} {δ : Nat}

theorem toll_small (V : List (List (Box (j+1)))) : toll V ≤ 1 := by
  unfold toll; split <;> decide

noncomputable def policy (V : List (List (Box (j+1)))) (δ : Nat) (u : Cut) :=
  if u=none then toll V else δ

theorem inherit_test (h : regular V) (ht : Test V P δ) (u : Cut) :
    Test (descend u V) (crop u P) (policy V δ u) := by
  intro w hw
  have he : Eligible (j:=j+1) δ (u,w) := by
    cases u with
    | none => exact Or.inr (Nat.succ_pos _)
    | some v =>
      unfold policy at hw
      rw [ite_eq_right (by simp : (some v : Cut) ≠ none)] at hw
      exact hw
  have hx := ht (u,w) he
  have hbit (C) (hc : C∈V) : bit C (u,w) = bit (crop u C) w := by
    apply bit_crop
    intro hn
    subst u
    rcases hw with hz|hz
    · have hs : stable V := by
        by_cases e : stable V
        · exact e
        simp [policy,toll,e] at hz
      exact flat_carry (h _ hc).1 (hs _ hc) w
    · exact carry_zero (h _ hc) w hz
  have hv : total V (fun C => bit C (u,w)) = total (descend u V) (fun C => bit C w) := by
    unfold total descend
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left hbit)
  rw [hv,mark_crop] at hx
  exact hx

end Ternary.Greylag
