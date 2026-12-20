import Ternary.PairRows
import Ternary.PairLimit

/-! Average the two invoices on each 4 x 4 grid, before summing
over the other three coordinates. -/
namespace Ternary.Active.Refine.Cascade.Pair
open Chart Lower
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j : Fin d}
  {H : Window d → Nat}

private theorem plane (ai : ¬A i) (aj : ¬A j) (ne : i ≠ j)
    (f : Frame L A H i j) (x : Window d) :
    allAt i (allAt j (paid L A H i j)) x + allAt i (allAt j (paid L A H j i)) x ≤
    11 * allAt i (allAt j (fun x => H x * Y L A x)) x := by
  let P (u : Cut) := full L A j (put x i u)
  let Q (v : Cut) := full L A i (put x j v)
  let F (u v : Cut) := Y L A (put (put x i u) j v)
  have s (u v) : full L A i (put (put x i u) j v) = Q v := by
    rw [put_comm _ _ _ _ _ ne,full_self]
  have t (u v) : full L A j (put (put x i u) j v) = P u := full_self _ _ _ _ _
  by_cases z : H x = 0
  · simp only [allAt,paid,f.same j aj,f.same i ai,z,Nat.zero_mul,sum4,sum3]; decide
  have b : H x = 1 := by have := f.bin x; omega
  have pr : sum4 P ≤ 2 := missing_two ai aj ne (f.bad x z)
  have pc : sum4 Q ≤ 2 := missing_two aj ai ne.symm ((f.swap ne).bad x z)
  have l (u v) : P u ≤ F u v := by
    unfold P F; rw [←full_self L A j (put x i u) v]; exact bounded _ _ _ _
  have r (u v) : Q v ≤ F u v := by
    unfold Q F
    rw [put_comm _ _ _ _ _ ne,←full_self L A i (put x j v) u]; exact bounded _ _ _ _
  have a (u) : P u ≤ 1 := by unfold P full; split <;> decide
  have c (v) : Q v ≤ 1 := by unfold Q full; split <;> decide
  simp only [allAt,paid,f.same j aj,f.same i ai,b,Nat.one_mul,
    axis_put_other _ _ _ _ ne.symm,axis_put_self,s,t]
  exact estimate P Q F a c l r pr pc

theorem frame_price (cov : Double L) (five : size A = 5)
    (shield : Shield L A H)
    (ai : ¬A i) (aj : ¬A j) (ne : i ≠ j) (f : Frame L A H i j) :
    Invoice L 33 32 (fun x => H x * Y L A x) := by
  have a := orientation cov five shield ai aj ne f
  have b := orientation cov five shield aj ai ne.symm (f.swap ne)
  have q := census_mono 1 1 (plane ai aj ne f)
  rw [census_add,census_mul,average,average,average,average,average,average] at q
  unfold Invoice
  change 33 * subtotal H (Y L A) ≤ _
  change _ ≤ 11*(4*(4*subtotal H (Y L A))) at q
  omega

end Ternary.Active.Refine.Cascade.Pair
