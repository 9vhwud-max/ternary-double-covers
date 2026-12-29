import Ternary.AntbirdSides

/-! The section coefficients are between zero and two with no projection casts. -/
namespace Ternary.Antbird
open Lower Chart
set_option maxHeartbeats 5170000
set_option maxRecDepth 5176

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}

theorem exact_tone (h : Covers L) (i : Fin d) (v : Fin 3) :
    Exact (rows L i) (tone L i v) :=
  pooled h _ _

theorem equation (B : List (Box k)) (x y p q r : Box k → Int)
    (hb : ∀ c, 2 * x c + y c = p c + q c + r c)
    (hy : Exact B y) (hp : Exact B p) (hq : Exact B q) (hr : Exact B r) :
    Exact B x := by
  intro t
  have eq (D : List (Box k)) :
      2 * zsum D (fun c => x c * (hit c t : Int)) +
        zsum D (fun c => y c * (hit c t : Int)) =
      zsum D (fun c => p c * (hit c t : Int)) +
        zsum D (fun c => q c * (hit c t : Int)) +
        zsum D (fun c => r c * (hit c t : Int)) := by
    induction D with
    | nil => rfl
    | cons c D ih =>
      have he := congrArg (fun a => a * (hit c t : Int)) (hb c)
      simp only [Int.add_mul,Int.mul_assoc] at he
      simp only [zsum_cons]
      omega
  have he := eq B
  rw [hy t,hp t,hq t,hr t] at he
  omega

theorem exact_level (h : Covers L) (i : Fin d) (v : Fin 3) :
    Exact (rows L i) (level L i v) :=
  equation _ _ _ _ _ _ (link L i v) (exact_tone h i v)
    (exact_tone h i 0) (exact_tone h i 1) (exact_tone h i 2)

theorem range (h : Covers L) (i : Fin d) (v : Fin 3)
    {c : Tail i} (hc : c ∈ rows L i) :
    0 ≤ level L i v c ∧ level L i v c ≤ 2 :=
  ⟨unsigned _ _ _ _,cap (exact_level h i v) (fun t _ => unsigned L i v t) c hc⟩

end Ternary.Antbird
