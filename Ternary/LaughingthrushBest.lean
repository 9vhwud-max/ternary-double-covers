import Ternary.LaughingthrushTwenty

/-! The exact mixed surplus coefficient in every positive dimension through five. -/
namespace Ternary.Laughingthrush
open Lower Chart
set_option maxHeartbeats 2570000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem rate5 (h : Mixed A U) :
    10*32 + A.length ≤ 10*(A.length+U.length) := by
  have a := Kokako.tight h
  have b := Waxbill.exclude11 h
  have c := twenty h
  have q := Ternary.five_exact.2 _ (expand h)
  simp only [List.length_append] at q
  omega

theorem above (h : Mixed A U) (n : 35≤A.length+U.length) :
    10*32 + A.length < 10*(A.length+U.length) := by
  have q := Ternary.five_exact.2 _ (expand h)
  simp only [List.length_append] at q
  omega

theorem best5 {q : Nat} :
    (∀ S M : List (Box 5), Mixed S M →
      q*32 + S.length ≤ q*(S.length+M.length)) ↔ 10≤q := by
  constructor
  · exact Kokako.best_range q
  intro e S M h
  have v := Nat.mul_le_mul_left (q-10) (Kokako.floor h)
  rw [Nat.sub_mul,Nat.sub_mul] at v
  have r := Nat.mul_le_mul_right (S.length+M.length) e
  have t := rate5 h
  omega

theorem through5 {d : Nat} {q : Nat} (lo : 0<d) (hi : d≤5) :
    (∀ S M : List (Box d), Mixed S M →
      q*2^d+S.length ≤ q*(S.length+M.length)) ↔ rate d≤q := by
  by_cases e : d=5
  · subst d; exact best5
  exact best lo (by omega)

theorem lower5 {d : Nat} {S M : List (Box d)} (h : Mixed S M)
    (lo : 0<d) (hi : d≤5) :
    rate d*2^d+S.length ≤ rate d*(S.length+M.length) :=
  (through5 lo hi).mpr (Nat.le_refl _) S M h

end Ternary.Laughingthrush
