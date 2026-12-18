import Ternary.Certificate

/-!
Integer certificates for the first eight dimensions. The local caps are
computed, not trusted as a table. See also the independent binomial-sum
calculation in `scripts/layers.py`.
-/
namespace Ternary.Chart

/-- Maximum of f on [0,n]. -/
private def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (peak f n) (f (n+1))

private theorem le_peak (f : Nat → Nat) {i n : Nat} (h : i ≤ n) : f i ≤ peak f n := by
  induction n with
  | zero => have hi : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ n ih =>
    rw [peak]
    by_cases hi : i ≤ n
    · exact Nat.le_trans (ih hi) (Nat.le_max_left _ _)
    · have he : i = n + 1 := by omega
      rw [he]; exact Nat.le_max_right _ _

/-- Caps for k-pair boxes at layer t. We take the positive part of each
candidate: this leaves the maximum unchanged since the choice q=r=0
has nonnegative score. -/
private def charge (F M : Nat → Nat) (k t : Nat) : Nat :=
  peak (fun r => peak (fun q =>
    30*F t + F (t+1)*(4*q+6*r) + M t*(q*(2*k+1)) - M t*(q*(3*r))) r) k

def coeff (xs : List Nat) (i : Nat) := xs.getD i 0

def costs (d a : Nat) (f m : List Nat) (k : Nat) : Nat :=
  2^k * (a + costWeight (d-k) (charge (coeff f) (coeff m) k) 0)

def majorant (d : Nat) (f m : List Nat) : Majorant d where
  F := coeff f
  M := coeff m
  K := charge (coeff f) (coeff m)
  localCap t k r q _ _ hq hr := by
    apply Nat.sub_le_iff_le_add.mp
    unfold charge
    refine Nat.le_trans ?_ (le_peak _ hr)
    exact le_peak (fun q =>
      30*coeff f t + coeff f (t+1)*(4*q+6*r) + coeff m t*(q*(2*k+1)) -
      coeff m t*(q*(3*r))) hq

private def certify {d target : Nat} (f m : List Nat) (a cap : Nat)
    (box : peak (costs d a f m) d ≤ cap)
    (strict : (target-1)*cap < a*(2*3^d) + allWeight d (fun t => 60*coeff f t) 0) :
    Certificate d target where
  toMajorant := majorant d f m
  a := a
  cap := cap
  boxCap _ hk := Nat.le_trans (le_peak (costs d a f m) hk) box
  strict := strict

-- The first list is indexed by the parent layer (initial zero included).
-- The second is indexed by the child layer. Missing entries are zero.
def cert1 : Certificate 1 3 :=
  certify [0, 1] []
    10 40 (by decide +kernel) (by decide +kernel)

def cert2 : Certificate 2 6 :=
  certify [0, 0, 1] []
    10 40 (by decide +kernel) (by decide +kernel)

def cert3 : Certificate 3 11 :=
  certify [0, 0, 6] [0, 15]
    100 800 (by decide +kernel) (by decide +kernel)

def cert4 : Certificate 4 20 :=
  certify [0, 0, 39, 34] [0, 90, 85]
    960 15360 (by decide +kernel) (by decide +kernel)

def cert5 : Certificate 5 37 :=
  certify [0, 0, 20, 12, 30, 34] [0, 25, 30, 75]
    600 19200 (by decide +kernel) (by decide +kernel)

def cert6 : Certificate 6 69 :=
  certify [0, 0, 240, 180, 306, 464, 938] [0, 300, 225, 765, 1160]
    9000 576000 (by decide +kernel) (by decide +kernel)

def cert7 : Certificate 7 129 :=
  certify [0, 0, 225, 180, 240, 468, 434, 2445] [0, 225, 225, 300, 1170, 1085]
    9900 1267200 (by decide +kernel) (by decide +kernel)

def cert8 : Certificate 8 241 :=
  certify [0, 0, 396, 300, 480, 540, 1062, 950, 11716] [0, 330, 300, 600, 675, 2655, 2375]
    19800 5068800 (by decide +kernel) (by decide +kernel)

end Ternary.Chart
