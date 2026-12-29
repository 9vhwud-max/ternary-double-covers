import Ternary.WhydahDirection

/-! The signed tiling inequality balances losses on different panels. -/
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

variable {P : List (Panel d)} {g : Nat}

def Low (P : List (Panel d)) := ∀ q ∈ P, DawnMix.Floor (left q)
def Clear (L : List (Item d)) (P : List (Panel d)) (r : Point d) :=
  ∀ q ∈ P, Light (images L q) (net L q r)

def Below (d : Nat) := ∀ k < d, DawnMix.Floor k
def Proper (P : List (Panel d)) := ∀ q ∈ P, left q < d

theorem enough (h : Below d) (hp : Proper P) : Low P :=
  fun q hq => h _ (hp q hq)

theorem audit (h : Covers L) (ht : Tiling P) (hf : Low P) (hc : Clear L P r) :
    2^d + total P (fun q => lost L q r) ≤
      L.length + total P (fun q => bonus L q r) := by
  have hb := total_le P (fun q => 2^left q + lost L q r)
    (fun q => rent L q r + bonus L q r)
    (fun q hq => local_bound h (hc q hq) (hf q hq))
  rw [total_plus,total_plus,tiles ht,budget ht] at hb
  exact hb

theorem choice (h : Covers L) (ht : Tiling P) (hf : Low P)
    (hl : L.length + g ≤ 2^d) (r : Point d) :
    (∃ q ∈ P, ∃ c ∈ images L q, net L q r c < 0) ∨
    g + total P (fun q => lost L q r) ≤ total P (fun q => bonus L q r) := by
  by_cases e : Clear L P r
  · have := audit h ht hf e
    exact Or.inr (by omega)
  left
  apply Classical.byContradiction
  intro hn
  exact e (fun q hq c hc => Int.le_of_not_gt (fun hh => hn ⟨q,hq,c,hc,hh⟩))

theorem funded (h : Covers L) (ht : Tiling P) (hf : Low P)
    (hc : Clear L P r) (hw : total P (fun q => bonus L q r) ≤
      total P (fun q => lost L q r)) : 2^d ≤ L.length := by
  have := audit h ht hf hc
  omega

end Ternary.Quelea
