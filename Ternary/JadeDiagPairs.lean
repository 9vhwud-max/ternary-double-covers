import Ternary.JadeDiagRows
import Ternary.BeaconCutCoins

/-! Point capacity now limits repeated tails quadratically. -/
namespace Ternary.JadeDiag
open Lower Chart DawnMix JadeDist BeaconCut
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box (d+2))} {R : List (Box d)}

theorem rowSquare (g : I → Nat) (h : ∀ i, g i ≤ 2) : 3*(cost g)^2 ≤ 4*tri g := by
  have e : ∀ a b c : I,
      let n := (pieces (a.val==1) (b.val==1) (c.val==1)).length +
        (pieces (a.val==2) (b.val==2) (c.val==2)).length
      3*n^2 ≤ 4*(a.val+b.val+c.val) := by decide
  exact e ⟨g 0,Nat.lt_succ_of_le (h 0)⟩ ⟨g 1,Nat.lt_succ_of_le (h 1)⟩
    ⟨g 2,Nat.lt_succ_of_le (h 2)⟩

noncomputable def copies (A M : List (Box (d+2))) (t : Box d) := times t A + times t M

theorem packetSquare (h : Optimal A M) (p : Represents A M R) (t : Box d) (m : t ∈ R) :
    (copies A M t)^2 ≤ 4*grid (fun i j => amount A M t (i,j)) := by
  have sq (a b : Nat) : 2*a*b ≤ a^2+b^2 := by
    rcases Nat.le_total a b with l|l <;> obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l <;> grind
  apply Nat.le_trans (Nat.pow_le_pow_left (capped h t).1 2)
  let r := fun i : I => cost (fun j => amount A M t (i,j))
  have q (i : I) : 3*(r i)^2 ≤ 4*tri (fun j => amount A M t (i,j)) :=
    rowSquare _ (fun j => small h.1 p t m _)
  have := q 0;have := q 1;have := q 2
  have := sq (r 0) (r 1);have := sq (r 0) (r 2);have := sq (r 1) (r 2)
  change (r 0+r 1+r 2)^2 ≤ 4*grid (fun i j => amount A M t (i,j))
  unfold grid;rw [tri];grind

private theorem full (n : Nat) : mass (top n) (fun _ => 2) = 2*3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [top,mass,ih,Nat.pow_succ];omega

private theorem commute (L : List (Box d)) (f : Box d → Nat) :
    mass (top d) (fun t => total L (fun b => f b*hit b t)) =
    total L (fun b => f b * 2^pairs b) := by
  induction L with
  | nil =>
    have z := mass_mul (top d) 0 (fun _ => 1)
    simpa using z
  | cons b L ih =>
    simp only [total_cons,mass_add,mass_mul,mass_hit,top_vol,ih]

theorem collisionCap (h : Optimal A M) (p : Represents A M R) :
    total R (fun t => (copies A M t)^2 * 2^pairs t) ≤ 72*3^d := by
  have e (i j : I) : total R (fun t => amount A M t (i,j) * 2^pairs t) = 2*3^d := by
    rw [←commute R (fun t => amount A M t (i,j)),funext (exactTotal h.1 p (i,j)),full]
  have y := total_le R _ _ (fun t m => Nat.mul_le_mul_right (2^pairs t) (packetSquare h p t m))
  simp only [grid,tri,Nat.add_mul,Nat.mul_assoc 4,total_plus,total_scale,e] at y
  omega

end Ternary.JadeDiag
