import Ternary.QuailSpoke

/-! Strict rank-three pricing in every odd ambient dimension at least seven. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z}
variable {n : Nat} {A : List (Box (n+1))}

variable {u i' j' : Fin (n+1)} {g : Fin (n+1) → Z}

theorem account (hd : 6 ≤ n) (a : C A 0 = 0) (b : C A 1 = 3) :
    sumCuts fee A + 4*(24*n*n + 6*n) =
    sumCuts minimum A + 4*((7*n-5)*C A 2 + 18*C A 3) := by
  unfold fee minimum
  rw [cut_add,cut_mul,cut_add,cut_mul,cut_mul,cut_mul,
    cut_add,Ibis.const_sum,cut_mul]
  unfold sumCuts; rw [all_axes,all_axes,all_axes,a,b]
  have z : n = n-1+1 := by omega
  have q : 2*n-1 = 2*(n-1)+1 := by omega
  have r : 7*n-5 = 7*(n-1)+2 := by omega
  rw [q,r]
  simp only [Nat.add_sub_cancel,
    show n+1-2=n-1 by omega, Nat.sub_zero]
  grind

theorem strict (hd : 6 ≤ n) (ev : n%2=0) (h : Double A)
    (a : C A 0 = 0) (b : C A 1 = 3) :
    24*n*n + 6*n < (7*n-5)*C A 2 + 18*C A 3 := by
  obtain ⟨s,c,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b c r
  have z := (matching_bound h a c r).1
  have f := account hd a b
  have w := Ibis.compare (F:=minimum) (G:=fee) (basic hd ev H)
  have r' : sumCuts minimum A < sumCuts fee A := by
    apply Nat.lt_of_le_of_ne w
    intro e
    by_cases q : 13 ≤ C A 2
    · exact no_equality hd ev H q e
    have t : n = 6 := by omega
    subst n
    rw [show C A 2 = 12 by omega] at f
    omega
  exact Nat.lt_of_mul_lt_mul_left (a:=4) (by omega)

theorem nine {L : List (Box 9)} (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3) :
    532 ≤ 17*C L 2 + 6*C L 3 := by
  have t := strict (n:=8) (by decide) (by decide) h a b
  have z := sixteen L
  rw [volume h,a,b] at z
  omega

end Ternary.Quail
