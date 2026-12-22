import Ternary.CometBuild
import Ternary.Marginal

/-! A qualitative equivalence at the threshold. The near-optimal
cycle schedules make a loss of just one mixed unit detectable in
some full dimension, even if equality for a schedule is impossible. -/
namespace Ternary.DawnMix
open Lower Lift
set_option maxHeartbeats 1500000

variable {d r : Nat}
def Mixed (S M : List (Box d)) := ∀ t, tally S t + 2*tally M t = 2
def Floor (d : Nat) := ∀ S M : List (Box d), Mixed S M → 2^d ≤ S.length + M.length
def Ordinary (d : Nat) := ∀ L : List (Box d), Double L → 2^d ≤ L.length

def lift (S M : List (Box d)) (L : List (Box r)) :=
  tensor S (partition r) ++ tensor M L

theorem lifted {S M : List (Box d)} {L : List (Box r)}
    (h : Mixed S M) (g : Double L) : Double (lift S M L) ∧
    (lift S M L).length = S.length*2^r + M.length*L.length := by
  constructor
  · intro t
    rw [lift,Cycle.count_join,count_tensor,count_tensor,(partition_spec r).2,g,
      Nat.mul_one,Nat.mul_comm _ 2]
    exact h _
  · rw [lift,List.length_append,len_tensor,len_tensor,(partition_spec r).1]

/-- Choose the exponent from the number of double-price boxes alone. -/
theorem convert {S M : List (Box d)} (h : Mixed S M)
    (u : S.length+M.length < 2^d) :
    ∃ L : List (Box (2^(M.length+2)+d)), Double L ∧
       L.length < 2^(2^(M.length+2)+d) := by
  let k := M.length+2
  let r := 2^k
  obtain ⟨C,g,w⟩ := CometBuild.upper (d:=r) (k:=k) (by unfold k;omega) (Nat.le_refl _)
  obtain ⟨a,b⟩ := lifted h g
  refine ⟨_,a,?_⟩
  rw [b,Nat.pow_add,Nat.mul_comm (2^r)]
  have v : M.length*C.length < (M.length+1)*2^r := by
    have e : (2*M.length+1)*C.length ≤ (2*M.length+2)*2^r := by
      rw [show 2*M.length+1=2*k-3 by unfold k;omega,
        show 2*M.length+2=2*k-2 by unfold k;omega];exact w
    have := Nat.two_pow_pos r
    by_cases c : C.length = 0
    · rw [c,Nat.mul_zero];exact Nat.mul_pos (by omega) this
    grind
  have f := Nat.mul_le_mul_right (2^r) (show S.length+(M.length+1) ≤ 2^d by omega)
  rw [Nat.add_mul] at f
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left v _) f

theorem ordinary_of_floor (p : Floor d) : Ordinary d := by
  intro L h
  simpa using p L [] (fun t => by rw [h];rfl)

theorem equivalence : (∀ d, Ordinary d) ↔ (∀ d, Floor d) := by
  constructor
  · intro a d S M h
    apply Classical.byContradiction;intro n
    obtain ⟨L,g,v⟩ := convert h (by omega)
    exact Nat.not_lt_of_ge (a _ _ g) v
  · exact fun h d => ordinary_of_floor (h d)

end Ternary.DawnMix
