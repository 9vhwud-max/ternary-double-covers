import Ternary.LarchClose

/-! An integer lower-bound certificate with independently selectable layers at each intermediate dimension. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

structure Quote (d : Nat) where
  fee : Nat → Nat
  rhs : Nat
  valid : ∀ L : List (Box d), Double L → rhs ≤ total L (fun b => fee (pairs b))

namespace Quote

variable {d b : Nat}

def start (lo : ∀ L : List (Box d), Double L → b ≤ L.length) (v : Nat) : Quote d :=
  ⟨fun _ => v, v*b, fun L h => by
    rw [total_const]; exact Nat.mul_le_mul_left _ (lo L h)⟩

def lift (q : Quote d) : Quote (d+1) :=
  ⟨Yarrow.step (d+1) q.fee, 3*(d+1)*q.rhs,
    fun L h => by
      have g := lift_cost q.fee q.rhs q.valid L h
      exact g⟩

def charge (q : Quote d) (f : List Nat) : Quote d :=
  ⟨fun k => q.fee k + Step.budget d (coeff f) k,
    q.rhs + allWeight d (fun t => 50400*coeff f t) 0,
    fun L h => by
      rw [total_plus]
      exact Nat.add_le_add (q.valid L h) (Step.layer (coeff f) h)⟩

def plus (q r : Quote d) : Quote d :=
  ⟨fun k => q.fee k+r.fee k,q.rhs+r.rhs,fun L h => by
    rw [total_plus]; exact Nat.add_le_add (q.valid L h) (r.valid L h)⟩

def scale (q : Quote d) (u : Nat) : Quote d :=
  ⟨fun k => u*q.fee k,u*q.rhs,fun L h => by
    rw [total_scale]; exact Nat.mul_le_mul_left u (q.valid L h)⟩

def fifth : Quote 5 := ⟨Yarrow.fee5,6622,fun L h => by
  rw [Yarrow.price5]; exact first_five h⟩

theorem top_three {L : List (Box d)} (h : Double L) (hd : 8 ≤ d) :
    18 ≤ 9*C L 0+2*C L 1+C L 2 ∧ 23 ≤ 12*C L 0+3*C L 1+C L 2 := by
  have p := Wren.low_parity h
  by_cases a : C L 0 = 0
  · have n : C L 1 ≠ 1 := by
      intro b
      have z : Xi L = fun _ => 0 := by
        funext i
        have := Xi_no_one h a i
        have r := sumI_ge (Xi L) i
        rw [sum_Xi,b] at r
        omega
      have r := sum_Xi L
      rw [z,sumI_zero,b] at r
      contradiction
    obtain ⟨u,v,w⟩ := Yarrow.sparse h (by omega)
    have := u a
    have := v a
    have := w a
    rcases (show C L 1 = 3 ∨ C L 1 = 5 ∨ C L 1 = 7 ∨ 9 ≤ C L 1 by omega) with e|e|e|e <;>
      omega
  omega

def first (a b : Nat) (k : Nat) :=
  a*(if k=0 then 1 else 0)+b*(if k=1 then 1 else 0)+(if k=2 then 1 else 0)

theorem first_total (L : List (Box d)) (a b : Nat) :
    total L (fun x => first a b (pairs x)) = a*C L 0+b*C L 1+C L 2 := by
  simp only [first,total_plus,total_scale,C]

def low18 (hd : 8 ≤ d) : Quote d :=
  ⟨first 9 2,18,fun L h => by rw [first_total]; exact (top_three h hd).1⟩

def low23 (hd : 8 ≤ d) : Quote d :=
  ⟨first 12 3,23,fun L h => by rw [first_total]; exact (top_three h hd).2⟩

theorem certify (q : Quote d) (a cap : Nat)
    (cost : ∀ i : Fin (d+1), q.fee i.val ≤ cap + a*2^i.val)
    (gap : cap*(b-1) + a*(2*3^d) < q.rhs)
    {L : List (Box d)} (h : Double L) : b ≤ L.length := by
  have u := total_le L (fun x => q.fee (pairs x)) (fun x => cap+a*2^pairs x)
    (fun x _ => cost ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩)
  rw [total_plus,total_const,total_scale,Chart.volume h] at u
  have v := Nat.lt_of_lt_of_le gap (Nat.le_trans (q.valid L h) u)
  apply Nat.le_of_not_lt
  intro lt
  exact Nat.not_le_of_lt v (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

end Quote

end Ternary.Larch
