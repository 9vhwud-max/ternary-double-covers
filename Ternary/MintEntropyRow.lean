import Ternary.MintEntropyBase

namespace Ternary.MintEntropy
set_option maxHeartbeats 3800000

/-- An occurrence omitting colour i visits exactly the complementary two
children to a singleton of colour i. All distinct colours meet once. -/
private theorem dispersion (a b c u v w t : Nat)
    (ha : t ≤ a+u) (hb : t ≤ b+v) (hc : t ≤ c+w) :
    let n := a+b+c+(u+v+w)
    let x := b+c+u
    let y := a+c+v
    let z := a+b+w
    let f := u+v+w
    x*x+y*y+z*z+f*f+2*t*n ≤ 2*n*n := by
  dsimp only
  have := Nat.mul_le_mul_right (b+v+(c+w)) ha
  have := Nat.mul_le_mul_right (a+u+(c+w)) hb
  have := Nat.mul_le_mul_right (a+u+(b+v)) hc
  have := Nat.zero_le (a*u)
  have := Nat.zero_le (b*v)
  have := Nat.zero_le (c*w)
  grind

theorem row (n f x y z a b c u v w t k : Nat)
    (ha : t ≤ a+u) (hb : t ≤ b+v) (hc : t ≤ c+w)
    (ex : a+x+f=n+u) (ey : b+y+f=n+v) (ez : c+z+f=n+w)
    (s : a+b+c+f=n) (q : u+v+w=f) (l : 0<n) (p : n ≤ 2^k) :
    cost k f+2*t+(cost k x+cost k y+cost k z) ≤ 2*cost k n := by
  have d : x*x+y*y+z*z+f*f+2*t*n ≤ 2*n*n := by
    rw [show x=b+c+u by omega,show y=a+c+v by omega,show z=a+b+w by omega,
        ←s,←q]
    exact dispersion _ _ _ _ _ _ _ ha hb hc
  have := slope k x n (by omega) p
  have := slope k y n (by omega) p
  have := slope k z n (by omega) p
  have := slope k f n (by omega) p
  have h : x+y+z+f=2*n := by omega
  have := congrArg (n * ·) h
  have := congrArg (cost k n * ·) h
  apply Nat.le_of_mul_le_mul_left _ l
  grind

end Ternary.MintEntropy
