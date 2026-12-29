import Ternary.FourspotConverse

/-! The compulsory cost of each tail and the exact unused budget. -/
namespace Ternary.Flyrobin
open Lower Chart
set_option maxHeartbeats 5210000
set_option maxRecDepth 5216

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin
open Fourspot

def reserve (t : Int) : Nat :=
  if t = 3 ∨ 5 ≤ t then 2 else 1

def tariff (t y : Int) : Nat :=
  if t = 4 ∧ y = 2 then 1 else 0

noncomputable def spare (L : List (Item d)) (i : Fin d) :=
  L.length - total (rows L i) (fun c => reserve (spans L i c))

noncomputable def bill (L : List (Item d)) (i : Fin d) (y : Tail i → Int) :=
  total (rows L i) (fun c => tariff (spans L i c) (y c))

theorem mass_pos {c : Tail i} (hc : c ∈ rows L i) : 1 ≤ spans L i c := by
  obtain ⟨a,ha,he⟩ := listed.mp hc
  have hu (v : Fin 3) : val i v a ≤ level L i v c := by
    have g := zsum_member (B:=L)
      (f:=fun b => if strip i b = c then val i v b else 0)
      (fun b _ => by
        split
        · have hn (s : Side) : 0 ≤ cell v s false := by
            cases s <;> rename_i x <;> revert v x <;> decide
          exact Int.mul_nonneg (Int.le_of_lt (price_ge b)) (hn _)
        exact Int.le_refl _) ha
    rw [ite_eq_left (show strip i a = c from he)] at g
    exact g
  have hn : 0 < val i 0 a + val i 1 a + val i 2 a := by
    unfold val
    rw [← Int.mul_add,← Int.mul_add]
    apply Int.mul_pos (price_ge a)
    have ht (s : Side) : 0 < cell 0 s false + cell 1 s false + cell 2 s false := by
      cases s <;> rename_i y <;> revert y <;> decide
    exact ht _
  unfold spans
  have := hu 0
  have := hu 1
  have := hu 2
  omega

theorem held (L : List (Item d)) (i : Fin d) :
    total (rows L i) (fun c => reserve (spans L i c)) + spare L i = L.length := by
  unfold spare
  apply Nat.add_sub_of_le
  rw [← counted L i]
  apply total_le
  intro c hc
  have := positive_count hc
  by_cases e : copiesAt L i c = 1
  · have := lone e
    unfold reserve; split <;> omega
  unfold reserve; split <;> omega

end Ternary.Flyrobin
