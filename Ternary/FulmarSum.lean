import Ternary.FulmarProjection

/-! Sum the two kinds of head prices at a fixed tail window. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

variable {A : List (Block j d)} {M : List (Box (d+j))}

def active (A : List (Block j d)) (w : Window d) := total A (fun a => mark w a.2)
def ordinary (A : List (Block j d)) (w : Window d) :=
  total A (fun a => mark w a.2*a.1.length)
def masks (j : Nat) (M : List (Box (d+j))) (w : Window d) :=
  total M (fun b => mark w (separate d j b).2)
def costAt (A : List (Block j d)) (M : List (Box (d+j))) (w : Window d) :=
  ordinary A w + masks j M w

theorem weighted_add (f g : Window j → Nat) :
    weighted 0 (fun c => f c + g c) = weighted 0 f + weighted 0 g := by
  simp only [weighted,Nat.mul_add,census_add]

theorem weighted_step (n : Nat) (f g : Window j → Nat) :
    weighted 0 (fun c => n*f c + g c) = n*weighted 0 f + weighted 0 g := by
  rw [weighted_add]
  unfold weighted
  rw [←census_mul]
  have h (c : Window j) : price (0+stars c)*(n*f c)=n*(price (0+stars c)*f c) :=
    Nat.mul_left_comm _ _ _
  simp only [h]

theorem left_bound (v : Valid A) (w : Window d) :
    weighted 0 (left A w) + 72*2^j*active A w ≤ 72*2^j*ordinary A w := by
  unfold active ordinary left
  induction A with
  | nil => simp [weighted,census_const]
  | cons a A ih =>
    have hp := v a (by simp)
    have ht := Nat.mul_le_mul_left (mark w a.2) (block_bound hp.1 hp.2.1 hp.2.2)
    have hi := ih (fun u hu => v u (by simp [hu]))
    simp only [total_cons]
    rw [weighted_step _ (CometCore.load a.1) (fun c =>
      total A (fun u => mark w u.2*CometCore.load u.1 c))]
    grind

theorem right_bound (hj : j≤21) (M : List (Box (d+j))) (w : Window d) :
    weighted 0 (right M w) ≤ 72*2^j*masks j M w := by
  unfold masks right
  induction M with
  | nil => simp [weighted,census_const]
  | cons b M ih =>
    have ht := Nat.mul_le_mul_left (mark w (separate d j b).2)
      (mask_bound hj (separate d j b).1)
    simp only [total_cons]
    rw [weighted_step _ (fun c => mark c (separate d j b).1)
      (fun c => total M (fun u =>
        mark w (separate d j u).2*mark c (separate d j u).1))]
    unfold mark at *
    grind

end Ternary.Fulmar
