import Ternary.CrimsonchatImage

/-! Normalize a nonnegative integer decomposition of the constant two. -/
namespace Ternary.Hawkeagle
open Lower Chart
set_option maxHeartbeats 5090000
set_option maxRecDepth 5096

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat

variable {B : List (Box k)} {u : Box k → Int}

def Exact (B : List (Box k)) (u : Box k → Int) :=
  ∀ p, zsum B (fun c => u c * (hit c p : Int)) = 2

def Light (B : List (Box k)) (u : Box k → Int) :=
  ∀ c ∈ B, 0 ≤ u c

def plain : (k : Nat) → Point k
  | 0 => ()
  | k+1 => (0,plain k)

theorem cap (h : Exact B u) (hu : Light B u) (c : Box k) (hc : c ∈ B) :
    u c ≤ 2 := by
  obtain ⟨p,hp,_⟩ := base_point c (plain k)
  have g := zsum_member (f:=fun b => u b * (hit b p : Int))
    (fun b hb => Int.mul_nonneg (hu b hb) (Int.natCast_nonneg _)) hc
  rw [h p,hp,Int.natCast_one,Int.mul_one] at g
  exact g

def pick (B : List (Box k)) (u : Box k → Int) (z : Int) :=
  B.filter (fun b => decide (u b = z))

def support (B : List (Box k)) (u : Box k → Int) :=
  total B (fun b => pos (u b))

theorem split_lists (h : ∀ c ∈ B, 0 ≤ u c ∧ u c ≤ 2) (p : Point k) :
    (pick B u 1).length + (pick B u 2).length = support B u ∧
    ((tally (pick B u 1) p + 2*tally (pick B u 2) p : Nat) : Int) =
      zsum B (fun c => u c * (hit c p : Int)) := by
  induction B with
  | nil => simp [pick,support,total,tally,zsum]
  | cons b B ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    have hb := h b List.mem_cons_self
    have he : u b = 0 ∨ u b = 1 ∨ u b = 2 := by omega
    rw [zsum_cons]
    unfold pick support at *
    rw [total_cons]
    unfold tally at *
    rcases he with e|e|e <;>
      simp only [e, pos, List.filter_cons, decide_true, ite_true,
        List.length_cons, List.map_cons, List.sum_cons, Int.zero_mul, Int.one_mul,
        Int.natCast_add, Int.natCast_mul] at * <;>
      simp at * <;> constructor <;> omega

end Ternary.Hawkeagle
