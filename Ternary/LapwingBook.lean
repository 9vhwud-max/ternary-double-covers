import Ternary.LapwingEven

/-! Construct actual lists of all-pair boxes split by a binary label. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

abbrev Col (n : Nat) := G n × G n
abbrev Data (n d : Nat) := Word (Col n) d

def col (a : Col n) (v : Fin 3) : G n :=
  if v = 0 then a.1 else if v = 1 then a.2 else zeroG n

def lhs (a : Col n) (v : Fin 3) : G n :=
  if v = 0 then a.2 else a.1

def rhs (a : Col n) (v : Fin 3) : G n :=
  if v = 2 then a.2 else zeroG n

def head (v : Fin 3) (A : List (Box d)) : List (Box (d+1)) :=
  A.map fun b => (Side.omitOne v,b)

/-- At the empty word keep just label zero. Prepending an omission
symbol translates the requested label by the column entry. -/
def book : {d : Nat} → Data n d → G n → List (Box d)
  | 0,_,b => if atom b = 1 then [()] else []
  | _+1,T,b =>
    head 0 (book T.2 (op b T.1.1)) ++ head 1 (book T.2 (op b T.1.2)) ++ head 2 (book T.2 b)

theorem all_pair (T : Data n d) (b : G n) : ∀ z ∈ book T b, Wall.AllPair z := by
  induction d generalizing b with
  | zero => intro z _; trivial
  | succ d ih =>
    have add (v) (c) : ∀ z ∈ head v (book T.2 c), Wall.AllPair z := by
      intro z hz
      obtain ⟨w,m,rfl⟩ := List.mem_map.mp hz
      exact ih T.2 c w m
    intro z hz
    rw [book,List.mem_append,List.mem_append] at hz
    rcases hz with (e|e)|e
    · exact add _ _ z e
    · exact add _ _ z e
    · exact add _ _ z e

theorem head_len (v : Fin 3) (A : List (Box d)) : (head v A).length = A.length :=
  List.length_map (fun z => (Side.omitOne v,z))

theorem head_sum (v : Fin 3) (A : List (Box d)) (f : Box (d+1) → Nat) :
    total (head v A) f = total A (fun z => f (Side.omitOne v,z)) :=
  map_sum A (fun z => (Side.omitOne v,z)) f

def counts (T : Data n d) (x : Point d) (b : G n) := tally (book T b) x

theorem empty_count (T : Data n 0) (x : Point 0) : counts T x = atom := by
  funext b
  unfold counts
  rw [book,atom_eq]
  split <;> rfl

theorem count_step (T : Data n (d+1)) (x : Point (d+1)) :
    counts T x = rise (counts T.2 x.2) (lhs T.1 x.1) (rhs T.1 x.1) := by
  funext b
  have e (v : Fin 3) (A : List (Box d)) : total (head v A) (fun z => hit z x) =
      (Side.omitOne v).hit x.1 * tally A x.2 := by
    rw [head_sum]
    exact total_scale A (fun z => hit z x.2) _
  change total (book T b) (fun z => hit z x) = _
  rw [book,join_sum,join_sum,e,e,e]
  have h : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
  rcases h with h|h|h <;> simp [h,rise,lhs,rhs,Side.hit,nil_right,counts]

end Ternary.Lapwing
