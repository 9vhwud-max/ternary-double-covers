import Ternary.KiteEnergy

/-! With few ordinary occurrences the normalized energy approaches
one on every three-axis deletion. No dimension minimality hypothesis. -/
namespace Ternary.Kite
open Lower Chart DawnMix
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)}

private theorem factor (j : Nat) (lo : 3 ≤ j) :
    3*(8*(j+1)+1) ≤ 2^(4*j) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction t with
  | zero => decide
  | succ t ih =>
    rw [←Nat.add_assoc,Nat.mul_add 4 (3+t),Nat.pow_add]
    omega

private theorem unit (j : Nat) (lo : 3 ≤ j) :
    3^(5*(j+1)) * (3*(8*(j+1)+1)) ≤ 2^(8*(j+1)) * 2^(4*j) := by
  refine Nat.mul_le_mul ?_ (factor j lo)
  rw [Nat.pow_mul,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private theorem finish (s m g N H R T u U : Nat) (e : s+m+g=N)
    (h : s*s ≤ H) (g0 : g ≤ H) (n : 2*H ≤ N) (r : 4 ≤ R) (p : 1 ≤ H)
    (scale : T*(R*H*H) ≤ 256*N) (f : u ≤ R*H)
    (a : 4*U ≤ 4*(N*m+(s+2)*(N*s))+(2*(u+2*s)+R*H)*(N*H)) :
    T*U ≤ (T+2048)*(s+m)^2 := by
  have ss : s ≤ H := by
    by_cases z : s=0
    · omega
    have := Nat.mul_le_mul_left s (show 1 ≤ s by omega);omega
  have t : 4*H ≤ R*H := Nat.mul_le_mul_right H r
  have y := Nat.mul_le_mul_right (N*H) (show 2*(u+2*s)+R*H ≤ 4*(R*H) by omega)
  have q := Nat.mul_le_mul_left N (show s*s+s+g ≤ 3*H by omega)
  have v := Nat.mul_le_mul_right N
    (show 3*H ≤ R*H*H by have := Nat.mul_le_mul_left (R*H) p;omega)
  have b := Nat.mul_le_mul_left g (show g ≤ N by omega)
  have z : U ≤ (s+m)^2+2*(R*H*H)*N := by
    have := congrArg (fun x => x*x) e
    have := congrArg (fun x => g*x) e
    have := congrArg (fun x => (s+m)*x) e
    grind
  have t := Nat.mul_le_mul_left T z
  have c := Nat.mul_le_mul_right N scale
  have low : N ≤ 2*(s+m) := by omega
  have := Nat.mul_le_mul low low
  grind

theorem sparseEnergy (h : Mixed A M) (p : A.length+M.length ≤ 2^d)
    {j : Nat} (lo : 3 ≤ j) (l : 17*j ≤ d) (u : d < 17*(j+1))
    (few : A.length ≤ 2^(2*j)) :
    2^j*Iris.energy (A++M) ≤ (2^j+2048)*(A.length+M.length)^2 := by
  have pow (x y : Nat) (z : x ≤ y) : 2^x ≤ 2^y := Nat.pow_le_pow_right (by decide) z
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le p
  have a := EmberLift.edgeDemand (k:=g) h (by omega)
  have c := (EmberLift.tight A).1
  have f := Nat.mul_le_mul few few
  rw [←Nat.pow_add,show 2*j+2*j=4*j by omega] at f
  have s : 2^j*(2^(8*(j+1))*2^(4*j)*2^(4*j)) ≤ 256*2^d := by
    rw [show 256=2^8 by decide,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
    exact pow _ _ (by omega)
  have b : 2*2^(4*j) ≤ 2^d := by
    rw [Nat.mul_comm,←Nat.pow_succ];exact pow _ _ (by omega)
  exact finish _ _ g _ _ _ _ _ _ e.symm f (by omega) b
    (pow 2 _ (by omega)) (Nat.two_pow_pos _) s (unit j lo)
    (priced (g:=g) h (by omega) (by omega) (by omega) (by omega))

theorem uniform {X Y : List (Box (d+3))} (h : Mixed X Y)
    (p : X.length+Y.length ≤ 2^(d+3)) (big : 51 ≤ d+3)
    (few : X.length ≤ 2^(2*((d+3)/17)))
    (i : Fin (d+3)) (j : Fin (d+2)) (k : Fin (d+1)) :
    2^((d+3)/17)*Iris.energy (Iris.project (X++Y) i j k) ≤
      (2^((d+3)/17)+2048)*(X.length+Y.length)^2 := by
  have := Nat.div_add_mod (d+3) 17
  have := Nat.mod_lt (d+3) (show 0<17 by decide)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Iris.sandwich _ i j k).1)
    (sparseEnergy h p (by omega) (by omega) (by omega) few)

end Ternary.Kite
