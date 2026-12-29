import Ternary.QueleaGlobal

/-! Count all occurrences once even when exceptional supports intersect. -/
namespace Ternary.Quelea
open Lower Chart
set_option maxHeartbeats 5130000
set_option maxRecDepth 5136

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle
open Canopybird
open Graywing
open Whydah

variable {P : List (Panel d)}

theorem no_bonus (h : ∀ a ∈ L, amount q r a > 0 → anchor q r a = 0 → 2 ≤ jumps q r a.1 → False) :
    bonus L q r = 0 := by
  have he (c : Box (left q)) : pos (net L q r c) ≤ paid L q r c := by
    apply Nat.le_of_not_gt
    intro g
    obtain ⟨a,ha,_,hp,hb,hk⟩ := windfall g
    exact h a ha hp hb hk
  unfold Graywing.bonus
  have hz (c : Box (left q)) : pos (net L q r c) - paid L q r c = 0 :=
    Nat.sub_eq_zero_of_le (he c)
  simp only [hz]
  generalize images L q = B
  clear h he hz
  induction B <;> simp_all [total]

theorem sparse (h : Covers L) (ht : Tiling P) (hf : Low P) (hc : Clear L P r)
    (hs : ∀ q ∈ P, ∀ a ∈ L, amount q r a > 0 → jumps q r a.1 ≤ 1) :
    2^d ≤ L.length := by
  apply funded h ht hf hc
  apply total_le
  intro q hq
  rw [no_bonus (L:=L) (q:=q) (r:=r) (fun a ha hv _ hk => by have := hs q hq a ha hv; omega)]
  exact Nat.zero_le _

theorem narrow (h : Covers L) (ht : Tiling P) (hf : Low P) (hc : Clear L P r)
    (hs : ∀ q ∈ P, ones q ≤ 1) : 2^d ≤ L.length :=
  sparse h ht hf hc (fun q hq a _ _ => Nat.le_trans (jumps_bound q r a.1) (hs q hq))

theorem confined (h : Covers L) (ht : Tiling P) (hf : Low P)
    (hp : ∀ q ∈ P, ∀ a ∈ L, amount q r a ≠ 0 → anchor q r a = 1) :
    2^d ≤ L.length := by
  have hc : Clear L P r := by
    intro q hq c _
    apply Int.le_of_not_gt
    intro g
    obtain ⟨a,ha,_,hv,he,_⟩ := deficit g
    have := hp q hq a ha (Int.ne_of_lt hv)
    omega
  apply funded h ht hf hc
  apply total_le
  intro q hq
  have he : bonus L q r = 0 := no_bonus fun a ha hv hb _ => by
    have := hp q hq a ha (Int.ne_of_gt hv)
    omega
  rw [he]
  exact Nat.zero_le _

end Ternary.Quelea
