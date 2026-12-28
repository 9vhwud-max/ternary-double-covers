import Ternary.RockfowlLevel

/-! The exact mixed minimum with a nonempty ordinary part through six axes. -/
namespace Ternary.Rockfowl
open Lower Chart
set_option maxHeartbeats 2580000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 6)}

theorem rate51 (h : Mixed A U) : 51*64+A.length ≤ 51*(A.length+U.length) := by
  have a := level64 h
  have z := Galah.lower6 (expand h)
  simp only [List.length_append] at z
  omega

theorem interval {q : Nat}
    (f : ∀ S M : List (Box 6), Mixed S M →
      q*64+S.length ≤ q*(S.length+M.length)) : 12≤q := by
  obtain ⟨S,M,v,m,n⟩ := attained6
  have p := f S M v
  rw [n,m] at p
  omega

theorem strict {d : Nat} {S M : List (Box d)} (h : Mixed S M)
    (l : 0<d) (t : d≤6) (a : S≠[]) : 2^d+1≤S.length+M.length := by
  have z : S.length≠0 := fun k => a (List.length_eq_zero_iff.mp k)
  have hh := level h l t
  omega

theorem sharp_cost {d : Nat} (l : 0<d) (t : d≤6) :
    (∀ S M : List (Box d), Mixed S M → S≠[] → 2^d+1≤S.length+M.length) ∧
    (∃ S M : List (Box d), Mixed S M ∧ S≠[] ∧ S.length+M.length=2^d+1) := by
  obtain ⟨S,M,h,s,n⟩ := attained d l
  have p : S≠[] := by
    intro x
    rw [x] at s
    simp [rate] at s
    omega
  exact ⟨fun _ _ h => strict h l t,S,M,h,p,n⟩

end Ternary.Rockfowl
