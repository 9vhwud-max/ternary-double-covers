import Ternary.SkylarkfinchPanel

/-! The signed image is an exact integer combination on the untouched positions. -/
namespace Ternary.Skylarkfinch
open Lower Chart
set_option maxHeartbeats 5070000
set_option maxRecDepth 5076

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem evaluate (q : Panel d) (r : Point d) (p : Point (left q)) (b : Box d) :
    score (wire q r p) b = scalar q r b * (hit (retain q b) p : Int) := by
  induction q with
  | endp => rfl
  | keep q ih =>
    change act (atLetter p.1) b.1 * score (wire q r.2 p.2) b.2 =
      scalar q r.2 b.2 * ((b.1.hit p.1 * hit (retain q b.2) p.2 : Nat) : Int)
    rw [act_point,ih,Int.natCast_mul,Int.mul_left_comm]
  | fix t q ih =>
    change cell r.1 b.1 t * score (wire q r.2 p) b.2 =
      cell r.1 b.1 t * scalar q r.2 b.2 * (hit (retain q b.2) p : Int)
    exact (congrArg (fun z => cell r.1 b.1 t * z) (ih r.2 p b.2)).trans
      (Int.mul_assoc _ _ _).symm

theorem projected (h : Covers L) (q : Panel d) (r : Point d) (p : Point (left q)) :
    zsum L (fun a => amount q r a * (hit (retain q a.1) p : Int)) = 2 := by
  have ht := probe_sum (normalized q r p) h
  simp only [evaluate,← Int.mul_assoc] at ht
  exact ht

end Ternary.Skylarkfinch
