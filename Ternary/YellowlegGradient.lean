import Ternary.YellowlegSigns

/-! Exact edge energy of a weighted signed sum. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

theorem same_step (a b c : Bal) :
    diff (addB a c) (addB b c) = diff a b ∧
    diff (subB a c) (subB b c) = diff a b := by
  have u : gap (subB (addB a c) (addB b c)) = gap (subB a b) := by
    simp only [gap,subB,addB]; omega
  have v : gap (subB (subB a c) (subB b c)) = gap (subB a b) := by
    simp only [gap,subB]; omega
  simp only [diff,mag,u,v,and_self]

theorem edge_congr {f g : Field d} (e : ∀ x y, diff (f x) (f y) = diff (g x) (g y)) :
    edges f = edges g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have u (j : Bool) : edges (cutF f j) = edges (cutF g j) :=
      ih fun x y => e (j,x) (j,y)
    have v : level (subF (cutF f false) (cutF f true)) =
        level (subF (cutF g false) (cutF g true)) :=
      equal_sum fun x _ => e (false,x) (true,x)
    simp only [edges,v,u]

theorem signed_diff (a : Bal) (n : Nat) :
    diff (addB a (n,0)) (subB a (n,0)) = 4*(n*n) := by
  have e : gap (subB (addB a (n,0)) (subB a (n,0))) = 2*n := by
    simp only [gap,subB,addB]; omega
  rw [diff,mag,e]
  grind

theorem gradient (w : Nat → Nat) (d : Nat) :
    edges (signed w d) = 4*2^d * energy (row d) w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h (j : Bool) : edges (cutF (signed w (d+1)) j) = edges (signed w d) := by
      apply edge_congr
      intro x y
      unfold cutF
      cases j
      · rw [(signed_step _ _).1,(signed_step _ _).1,(same_step _ _ _).1]
      · rw [(signed_step _ _).2,(signed_step _ _).2,(same_step _ _ _).2]
    have y : row (d+1) = d :: row d := by simp [row,axes,home,face]
    rw [edges,h,h,ih]
    simp only [level,subF,cutF,(signed_step _ _).1,(signed_step _ _).2,fold_diff,
      signed_diff,total_const,group_size,y,energy,total_cons,Nat.pow_succ]
    grind

end Ternary.Yellowleg
