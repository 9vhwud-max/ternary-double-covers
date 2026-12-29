import Ternary.GuiraTrim

/-! No simultaneous point repricing of a signed cylinder system can be a rooted obstruction. -/
namespace Ternary.Guira
open Lower Chart
set_option maxHeartbeats 3180000
set_option maxRecDepth 4096

open Greylag Rosella Piculet Seabird
variable {n : Nat} {q : Crane.Cuts n → Nat} {X : Crane.Cuts n}
variable {R : List (Row (Fin n))} {r : Row (Fin n)}
theorem lower (c : R.Pairwise Clash) (b : Twite.Regular q)
    (h : Boundary (Oropendola.price R) q) (k : Keeps (Oropendola.price R) q) :
    2^n+(trim R).length≤q []+1 := by
  have a := Twite.regular (clear c)
  rw [←Oropendola.root (clear c)]
  apply separation a b (warm (clear c) (fun _ t => moves t))
  · intro X s l t
    have := h X s l t
    have := leaf (clear c) s l
    have := leaf c s l
    have := le_score R X
    omega
  intro i Y s l t z
  exact k i Y s l t (zero c s l z)

theorem low (R : List (Row (Fin n))) (X : Crane.Cuts n) :
    0≤Piculet.score R X+↑R.length := by
  induction R with
  | nil => simp [Piculet.score]
  | cons r R ih =>
    rw [Piculet.score,List.length_cons]
    have := bounded r X
    omega

theorem cap (c : R.Pairwise Clash) (b : Twite.Regular q)
    (h : Boundary (Oropendola.price R) q) (i : Fin n) :
    2^(n-1)≤q [(i,none)]+(trim R).length := by
  have a := starred (Twite.regular c) b h (X:=[(i,none)])
    (by simp [Valid]) ⟨i,List.mem_cons_self⟩
  have := Oropendola.single c i
  have := le_score R [(i,none)]
  have := low (trim R) [(i,none)]
  omega

theorem exclusion (c : R.Pairwise Clash) (h : Boundary (Oropendola.price R) q)
    (k : Keeps (Oropendola.price R) q) : ¬Goldeneye.Alarm q := by
  intro t
  have a := lower c t.rules h k
  let i : Fin n := ⟨0,t.pos⟩
  have y := cap c t.rules h i
  have := t.root
  have := Goldeneye.discount t i
  omega

end Ternary.Guira
