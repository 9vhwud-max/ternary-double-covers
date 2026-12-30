import Ternary.ReedtailFork

/-! A recursive chain partition of all the initial masks. -/
namespace Ternary.Reedtail
open Cycle Lift
set_option maxHeartbeats 6350000
set_option maxRecDepth 6356

variable {d : Nat}

abbrev Rows (n : Nat) := List (List (Box n))

/-- Each nonempty input row gives lengths m+1 and m-1. -/
def splitRow : List (Box d) → Rows (d+1)
  | [] => []
  | a::t => [(.omitOne 2,a) :: front (.one 2) (a::t), front (.omitOne 2) t]

def rows : (n : Nat) → Rows n
  | 0 => [[()]]
  | n+1 => (rows n).flatMap splitRow

theorem row_links (n : Nat) : ∀ L ∈ rows n, Linked L := by
  induction n with
  | zero =>
    intro L h
    simp [rows] at h
    subst L
    intro i a b _ he
    change ([] : List (Box 0))[i]? = some b at he
    simp at he
  | succ n ih =>
    intro L h
    rw [rows] at h
    obtain ⟨M,u,v⟩ := List.mem_flatMap.mp h
    have l := ih M u
    cases M with
    | nil => simp [splitRow] at v
    | cons a t =>
      simp only [splitRow, List.mem_cons, List.not_mem_nil, or_false] at v
      rcases v with rfl|rfl
      · exact prepend (first a) (extend (.one 2) l)
      · exact extend _ (skip l)

theorem pieces (L : List (Box d)) (x : Point (d+1)) :
    tally (splitRow L).flatten x = tally L x.2 := by
  cases L with
  | nil => rfl
  | cons a t =>
    have w : (Side.one 2).hit x.1 + (Side.omitOne 2).hit x.1 = 1 := by
      simp only [Side.hit]; split <;> decide
    have ht (b : Side) := count_front b (a::t) x
    have T : tally (front (.omitOne 2) (a::t)) x =
        hit (d:=d+1) (.omitOne 2,a) x + tally (front (.omitOne 2) t) x := rfl
    rw [ht] at T
    simp only [splitRow, List.flatten_cons, List.flatten_nil, List.append_nil]
    change hit (d:=d+1) (.omitOne 2,a) x +
      tally (front (.one 2) (a::t) ++ front (.omitOne 2) t) x = _
    rw [count_join,ht]
    grind

theorem split_all (L : Rows d) (x : Point (d+1)) :
    tally (L.flatMap splitRow).flatten x = tally L.flatten x.2 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatten_append, count_join, pieces,
        ih, List.flatten_cons, count_join]

theorem covered (d : Nat) (x : Point d) : tally (rows d).flatten x = 1 := by
  induction d with
  | zero => rfl
  | succ n ih => rw [rows, split_all, ih]

end Ternary.Reedtail
