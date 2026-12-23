import Ternary.YarrowPass

/-! Propagating a lower bound on six-faces without rounding on the
two intermediate levels. -/
namespace Ternary.Yarrow
open Lower Chart Joint Xylem
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def step (n : Nat) (w : Nat → Nat) (k : Nat) :=
  (n-k)*w k+2*k*w (k-1)

def nines := step 9 (step 8 (step 7 (fun _ => 104832000)))

def mix := Step.budget 9 (coeff [0,0,0,0,9828,7423,17472,51254])

theorem propagate {b : Nat} (lo : ∀ A : List (Box 6), Double A → b ≤ A.length)
    {L : List (Box 9)} (h : Double L) :
    27*(24*(21*(104832000*b))) +
      allWeight 9 (fun t => 50400*coeff [0,0,0,0,9828,7423,17472,51254] t) 0 ≤
      228953088000*L.length + 481572000*(2*3^9) := by
  have r6 (A : List (Box 6)) (ha : Double A) :
      104832000*b ≤ total A (fun _ => 104832000) := by
    rw [total_const]
    exact Nat.mul_le_mul_left _ (lo A ha)
  have r7 := @lift_cost 6 (fun _ => 104832000) _ r6
  have r8 := @lift_cost 7 (step 7 (fun _ => 104832000)) _ r7
  have r9 := @lift_cost 8 (step 8 (step 7 (fun _ => 104832000))) _ r8 L h
  have cap : ∀ k : Fin 10,
      nines k.val + mix k.val ≤ 228953088000+481572000*2^k.val := by decide +kernel
  have upper := total_le L (fun x => nines (pairs x)+mix (pairs x))
    (fun x => 228953088000+481572000*2^pairs x)
    (fun x _ => cap ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_plus,total_plus,total_const,total_scale,Chart.volume h] at upper
  exact Nat.le_trans (Nat.add_le_add r9
    (Step.layer (coeff [0,0,0,0,9828,7423,17472,51254]) h)) upper

theorem to_nine (lo : ∀ A : List (Box 6), Double A → 77 ≤ A.length)
    {L : List (Box 9)} (h : Double L) : 493 ≤ L.length := by
  have p := propagate lo h
  have strict : 228953088000*492 + 481572000*(2*3^9) <
      27*(24*(21*(104832000*77))) +
        allWeight 9 (fun t => 50400*coeff [0,0,0,0,9828,7423,17472,51254] t) 0 := by
    decide +kernel
  have := Nat.lt_of_lt_of_le strict p
  omega

theorem nine_if (no : ∀ A : List (Box 5), Double A → ¬Poor A)
    {L : List (Box 9)} (h : Double L) : 493 ≤ L.length :=
  to_nine (fun _ => six_if no) h

end Ternary.Yarrow
