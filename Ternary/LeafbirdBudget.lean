import Ternary.LeafbirdStrip

/-! Account for high rows, high columns and high transverse lines on the same plane. -/
namespace Ternary.Leafbird
open Lower Chart
set_option maxHeartbeats 2940000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
theorem high_line {x : Strip} (h : Greylag.four x%2=0) :
    2*tri (fun i => high (x (some i))) + 2*lit (x none) ≤ Greylag.four x := by
  have a := high_bound (x (some 0))
  have b := high_bound (x (some 1))
  have c := high_bound (x (some 2))
  simp only [tri,Greylag.four] at *
  unfold lit;split <;> omega

theorem budget {q : Plate} (r : Rules q) :
    hot (interior q)+useCount (turn q none)+half (q none)≤2*rate q := by
  have v := le3 (fun i : Ltr => high_line (r.horizontal (some i)))
  simp only [add3,mul3] at v
  have a : 2*hot (interior q)+2*useCount (turn q none)≤
      tri (fun i => Greylag.four (q (some i))) := v
  have t := r.exact_rate
  have e : Greylag.four (q none)=2*half (q none) := split_row _ (r.horizontal none)
  change tri (fun i => Greylag.four (q (some i))) + Greylag.four (q none)=4*rate q at t
  omega

theorem budget_both {q : Plate} (r : Rules q) (a b c d : Votes) :
    hot (interior q)+addOn (record (turn q none) a b) (record (q none) c d)≤2*rate q := by
  have p := budget r
  have y := budget (flip r)
  have t : hot (interior (turn q))=hot (interior q) :=
    sq_flip (fun i j => high (interior q i j))
  rw [t,rate_turn,turn_back] at y
  simp only [addOn,record];omega

theorem covered {q : Mat} {a b : Votes}
    (x : ∀ i j, a i≤high (q i j)) (y : ∀ i j, b j≤high (q i j)) :
    forced (tri a) (tri b)≤hot q := by
  have t := sq_le (fun i j => union_le (x i j) (y i j) (unit_high _))
  rw [sq_add,sq_add] at t
  have m : sq (fun i j => a i*b j)=tri a*tri b := by
    unfold sq
    simp only [mul3]
    simp only [tri,Nat.add_mul]
  rw [m] at t
  change sq (fun i _ => a i)+sq (fun _ j => b j)≤hot q+tri a*tri b at t
  simp only [forced,sq,tri] at t ⊢;omega

theorem grant {q : Plate} (r : Rules q) (a b c d : Votes) {k : Nat}
    (x : ∀ i j, a i≤high (interior q i j)) (y : ∀ i j, d j≤high (interior q i j))
    (z : k≤hot (interior q)) :
    Grant (record (turn q none) a b) (record (q none) c d) k (rate q) := by
  have t := budget_both r a b c d
  have g := covered x y
  refine ⟨Nat.le_trans z (hot_cap _),?_,by omega⟩
  exact Nat.le_trans (Nat.add_le_add_right g _) t

end Ternary.Leafbird
