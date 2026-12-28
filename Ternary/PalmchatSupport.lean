import Ternary.BellbirdBridge

/-! Read the flags at two minimum letters in one parent list. -/
namespace Ternary.Palmchat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
/-- Pair-flag supports of a minimum, in the order A,A,centre,J,J. -/
def ban (a b c t j : Nat) :=
  if (a=0 ∧ b=0 ∧ ((c=1 ∧ t=0 ∧ j=0) ∨ (c=0 ∧ t=1 ∧ j=1))) ∨
     (a=1 ∧ b=1 ∧ ((t=0 ∧ j=0) ∨ c=1)) then 0 else 1

theorem term_le {x : Box 6} (p : x∈L) (F : Weight) : F x≤total L F := by
  induction L with
  | nil => simp at p
  | cons y l ih =>
    rw [total_cons]
    rcases List.mem_cons.mp p with rfl|p
    · omega
    have := ih p
    omega

theorem accepts (f : Frame L s u a b c t j) {x : Box 6} (p : x∈L) :
    ht x s u * ban (bit x a) (bit x b) (bit x c) (bit x t) (bit x j)=0 := by
  have l : Violet.row L s u a b c t j ban=0 := f.cost ban
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (term_le p (fun y => ht y s u *
    ban (bit y a) (bit y b) (bit y c) (bit y t) (bit y j))) (Nat.le_of_eq l))

def rank (A B C T J : Nat) := A+B+C+T+J

/-- The last three parameters of a row are hits, not pair flags. -/
def valid (A B C T J U V Y : Nat) :=
  1≤U+V+Y ∧ U+V+Y≤2 ∧ U*ban A B C T J=0

theorem hits3 (x : Box 6) (s : I) (p : u≠α) (q : v≠α) (r : u≠v) :
    ht x s u+ht x s v+ht x s α=1+bit x s := by
  have h := hit_sum x s
  rw [Sora.perm3 _ p q r] at h
  omega

theorem row_rank (e : Six s a b c t j) (x : Box 6) (p : u≠α) (q : v≠α)
    (r : u≠v) :
    pairs x=rank (bit x a) (bit x b) (bit x c) (bit x t) (bit x j)+
      (ht x s u+ht x s v+ht x s α-1) := by
  have := hits3 x s p q r
  have := e.mass x
  unfold rank
  omega

end Ternary.Palmchat
