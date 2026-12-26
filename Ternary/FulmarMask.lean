import Ternary.FulmarPrice

/-! A mask of arbitrary shape never exceeds the unit budget. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

def weighted (k : Nat) (f : Window j → Nat) :=
  census 1 1 (fun c => price (k+stars c)*f c)

theorem parts (b : Box j) (k : Nat) :
    weighted k (fun c => vol c b % 2) = 2^pairs b * avg (j-pairs b) k := by
  unfold weighted
  induction j generalizing k with
  | zero => simp [census,vol,pairs,stars,avg]
  | succ n ih =>
    have hp := pairs_le b.2
    cases e : b.1 with
    | one v =>
      have eq : census 1 1 (d:=n+1) (fun c => price (k+stars c)*(vol c b%2)) =
          census 1 1 (d:=n) (fun c => price (k+stars c)*(vol c b.2%2)) +
          census 1 1 (d:=n) (fun c => price (k+1+stars c)*(vol c b.2%2)) := by
        rw [census,←census_add]
        apply congrArg
        funext c
        have w : k+(1+stars c)=k+1+stars c := by omega
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
          simp [vol,e,stars,w,overlap,Side.hit,Nat.add_comm]
      rw [eq,ih,ih,pairs,e]
      simp only [show n+1-pairs b.2 = n-pairs b.2+1 by omega,avg,Nat.mul_add]
    | omitOne v =>
      have eq : census 1 1 (d:=n+1) (fun c => price (k+stars c)*(vol c b%2)) =
          2 * census 1 1 (d:=n) (fun c => price (k+stars c)*(vol c b.2%2)) := by
        rw [census,←census_mul]
        apply congrArg
        funext c
        have w (x : Nat) : (x+x)%2=0 := by omega
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
          simp [vol,e,stars,overlap,Side.hit,w,Nat.two_mul]
      rw [eq,ih,pairs,e]
      simp only [Nat.succ_sub_succ_eq_sub,Nat.pow_succ]
      ac_rfl

theorem mask_bound (hj : j≤21) (b : Box j) :
    weighted 0 (fun c => vol c b%2) ≤ 72*2^j := by
  have hp := pairs_le b
  rw [parts]
  have ht := Nat.mul_le_mul_left (2^pairs b) (avg_bound (n:=j-pairs b) (by omega))
  rw [Nat.mul_left_comm  _ 72,←Nat.pow_add,Nat.add_sub_of_le hp] at ht
  exact ht

end Ternary.Fulmar
