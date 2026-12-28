import Ternary.ChoughAccount

/-! A single axis keeps the missing sides in rank five. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

/-- Contributions of rank k before shrinking the distinguished coordinate. -/
def bar (s : I) (k : Nat) (x : Box 6) := if pairs x=k ∧ bit x s=1 then 1 else 0
def gap (s : I) (k : Nat) (x : Box 6) := if pairs x=k ∧ bit x s=0 then 1 else 0
def nPair (L : List (Box 6)) (s : I) (k : Nat) := total L (bar s k)
def nGap (L : List (Box 6)) (s : I) (k : Nat) := total L (gap s k)
def faceSum (L : List (Box 6)) (s : I) (k : Nat) :=
  C (restrictList L s 0) k + C (restrictList L s 1) k + C (restrictList L s 2) k

theorem flag_alt (x : Box 6) (s : I) : bit x s=0 ∨ bit x s=1 := by
  unfold bit; cases axis x s <;> simp [isPair]

theorem halves (L : List (Box 6)) (s : I) (k : Nat) :
    nPair L s k+nGap L s k=C L k := by
  unfold nPair nGap C
  rw [← total_plus]
  apply congrArg (total L); funext x
  rcases flag_alt x s with e|e <;> simp [bar,gap,e]

theorem letter_total (L : List (Box 6)) (s : I) (u : Letter) (k : Nat) :
    C (restrictList L s u) k =
    total L (fun x => ht x s u * (gap s k x+bar s (k+1) x)) := by
  unfold C
  rw [restrict_total]
  apply congrArg (total L); funext x
  have p : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
  rcases flag_alt x s with e|e <;> simp [gap,bar,ht,p,e]

theorem transfer (L : List (Box 6)) (s : I) (k : Nat) :
    faceSum L s k=nGap L s k + 2*nPair L s (k+1) := by
  simp only [faceSum,letter_total,nGap,nPair,← total_scale,← total_plus]
  apply congrArg (total L); funext x
  rw [← Nat.add_mul,← Nat.add_mul]
  have y : ht x s 0+ht x s 1+ht x s 2=1+bit x s := hit_sum x s
  rw [y]
  rcases flag_alt x s with e|e <;> simp [e,gap,bar]

theorem top (L : List (Box 6)) (s : I) :
    nPair L s 6=C L 6 := by
  unfold nPair C
  apply congrArg (total L); funext x
  have := pairs_le (shrink x s)
  have p : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
  unfold bar
  have := bits x s
  split <;> split <;> omega

theorem axis_price (h : Double L) (s : I) :
    141 ≤ depth L s + nGap L s 5 + 2*C L 6 := by
  have a := transfer L s 5
  rw [show (5:Nat)+1=6 from rfl,top] at a
  have := child (restrict_double h s 0)
  have := child (restrict_double h s 1)
  have := child (restrict_double h s 2)
  unfold faceSum at a
  unfold depth
  omega

end Ternary.Chough
