import Ternary.FulvettaSeparate

/-! The shifted quadratic is superadditive once both positive surpluses are integral. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open FiberPair Junco Tilia
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

/-- Moving columns are paid once; the remaining mass controls all edges. -/
def Charge (h e : Nat) :=
  (h=0 → e=0) ∧ e≤h*h+3*h+2

def Fits (n r e : Nat) :=
  r+2≤n ∧ Charge (n-r-2) e

theorem combine {a b u v : Nat} (s : Charge a u) (t : Charge b v) :
    Charge (a+b) (u+v) := by
  by_cases x : a=0
  · rw [s.1 x,x,Nat.zero_add,Nat.zero_add];exact t
  by_cases y : b=0
  · rw [t.1 y,y,Nat.add_zero,Nat.add_zero];exact s
  constructor
  · omega
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]
  have z : 0<a*b := Nat.mul_pos (by omega) (by omega)
  have := s.2;have := t.2
  omega

theorem add_fits {m n i j u v : Nat} (s : Fits m i u) (t : Fits n j v) :
    Fits (m+n-2) (i+j) (u+v) := by
  have := s.1;have := t.1
  refine ⟨by omega,?_⟩
  rw [show m+n-2-(i+j)-2=m-i-2+(n-j-2) by omega]
  exact combine s.2 t.2

theorem read_fits {n r e : Nat} (s : Fits n r e) :
    r+2≤n ∧ (n=r+2 → e=0) ∧ e+(n-r)≤(n-r)*(n-r) := by
  have := s.1
  refine ⟨this,fun _ => s.2.1 (by omega),?_⟩
  have := s.2.2
  conv => rhs;rw [show n-r=n-r-2+2 by omega,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

end Ternary.Fulvetta
