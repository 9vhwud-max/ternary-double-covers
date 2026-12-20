import Ternary.ProbeProduct

/-! A tilted pair of coordinate distributions. The fine one knows the
edge; the other knows just whether it contains the distinguished symbol. -/
namespace Ternary.Projection
open Lower Chart

structure Tilt (n : Nat) where
  k : Nat
  x : Nat
  y : Nat
  u : Nat
  v : Nat
  positive : 0 < k
  norm : x+y = 12*k
  chosen : u^(n+1) ≤ x^n*(6*k)
  partner : v^(n+1) ≤ y^n*(2*k)
  outside : v^(n+1) ≤ (6*k)^n*(4*k)

namespace Tilt
variable {n d : Nat} (t : Tilt n)

def fine : Kernel := fun q s z =>
  if overlap z s = 1 then
    if bit q s then (if q=some z then t.x else t.y) else 6*t.k
  else 0

def rough : Kernel := fun q s z =>
  if q.isSome then
    if bit q s then (if q=some z then 6*t.k else 2*t.k)
    else if q=some z then 0 else 4*t.k
  else 3*t.k

def W (q : Probe) (z : Cut) := if q.isSome then (if q = some z then t.u else t.v) else 1
def D (q : Probe) := if q.isSome then 1 else (6*t.k)^n*(3*t.k)

/-- Every side selects exactly two out of four symbols. -/
private theorem uniform (s : Side) :
    four (fun z => if overlap z s = 1 then 1 else 0) = 2 := by
  cases s <;> decide +revert

private theorem singleton_sum (a b : Nat) (v : Cut) :
    four (fun z => if v=z then a else b) = a + 3*b := by
  cases v with
  | none => simp [four]; omega
  | some i =>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      simp [four,show (0:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,
        show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 2 by decide,
        show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> omega

private theorem f_mass (q : Probe) (s : Side) : four (t.fine q s) = 12*t.k := by
  have h := uniform s
  have hn := t.norm
  by_cases hb : bit q s = true
  · cases q with
    | none => simp [bit] at hb
    | some z =>
      have e : overlap z s = 1 := of_decide_eq_true hb
      unfold fine
      simp only [hb,ite_true,Option.some.injEq]
      have hw := singleton_sum t.x 0 z
      have hz := singleton_sum t.y 0 z
      have aux : four (fun a => if overlap a s = 1 then (if z=a then t.x else t.y) else 0)
          + four (fun a => if z=a then t.y else 0) =
          four (fun a => if z=a then t.x else 0) + t.y*four (fun a => if overlap a s=1 then 1 else 0) := by
        have eq (a : Cut) :
            (if overlap a s = 1 then (if z=a then t.x else t.y) else 0) +
            (if z=a then t.y else 0) =
            (if z=a then t.x else 0) + t.y*(if overlap a s=1 then 1 else 0) := by
          by_cases ee : z=a
          · subst a; simp [e]
          · simp [ee]; split <;> simp
        have := eq none
        have := eq (some 0)
        have := eq (some 1)
        have := eq (some 2)
        simp only [four,Nat.mul_add]
        omega
      rw [h,hw,hz] at aux
      omega
  · have h' : four (t.fine q s) = four (fun z => if overlap z s = 1 then 1 else 0) * (6*t.k) := by
      rw [← four_scale]
      apply congrArg four
      funext z; simp [fine,hb]; split <;> simp
    rw [h',h]; omega

private theorem r_mass (q : Probe) (s : Side) : four (t.rough q s) = 12*t.k := by
  cases q with
  | none => simp [four,rough]; omega
  | some z =>
    unfold rough
    by_cases hb : bit (some z) s = true <;> simp only [hb,Option.isSome_some,
      Bool.false_eq_true,ite_true,ite_false,Option.some.injEq,singleton_sum] <;> omega

private theorem compare (q : Probe) (s r : Side) (z : Cut) (he : bit q s = bit q r)
    (hs : overlap z s = 1) : t.D q * t.W q z ^ (n+1) ≤ t.fine q s z ^ n * t.rough q r z := by
  cases q with
  | none => simp [D,W,fine,rough,hs,bit]
  | some i =>
    simp only [D,W,fine,rough,hs,← he,Option.isSome_some,ite_true,Nat.one_mul,Option.some.injEq]
    by_cases hz : i=z
    · subst i
      simpa only [bit,hs,decide_true,ite_true] using t.chosen
    · rw [ite_eq_right hz]
      cases hh : bit (some i) s <;> simp [hz]
      · exact t.outside
      · exact t.partner

def test : Test n :=
  ⟨t.fine,t.rough,t.W,t.D,12*t.k,t.f_mass,t.r_mass,t.compare⟩

theorem rate {a b : Nat}
    (h : a*((12*t.k)^(n+1)*2^n) ≤ b*(t.u+3*t.v)^(n+1)) (p : Query d) :
    a^size p * ((12*t.k)^(n+1)*2^n)^d ≤
      b^size p * (factors t.D p * factors (fun q => four (t.W q)) p ^ (n+1)) := by
  induction d with
  | zero => simp [size,factors]
  | succ d ih =>
    have hp := ih p.2
    have e : (if p.1.isSome then a else 1) * ((12*t.k)^(n+1)*2^n) ≤
        (if p.1.isSome then b else 1) * (t.D p.1 * four (t.W p.1)^(n+1)) := by
      cases he : p.1 with
      | some z =>
        unfold W
        simpa only [D,Option.isSome_some,ite_true,Nat.one_mul,Option.some.injEq,singleton_sum] using h
      | none =>
        change 1 * ((12*t.k)^(n+1)*2^n) ≤ 1 * ((6*t.k)^n*(3*t.k)*4^(n+1))
        rw [Nat.pow_succ,Nat.pow_succ 4, show 12*t.k = 6*t.k*2 by omega,
          Nat.mul_pow,show (4:Nat)^n = 2^n*2^n by rw [← Nat.mul_pow]]
        exact Nat.le_of_eq (by grind)
    have hz := Nat.mul_le_mul hp e
    rw [size,factors,factors,Nat.pow_succ _ d,Nat.mul_pow (four (t.W p.1)) _ (n+1)]
    by_cases hs : p.1.isSome = true
    · simp only [hs,ite_true]
      rw [Nat.pow_succ a,Nat.pow_succ b]
      simp only [hs,ite_true] at hz
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hz (Nat.le_of_eq (by ac_rfl)))
    · simp only [hs,Bool.false_eq_true,ite_false,Nat.one_mul] at hz ⊢
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hz (Nat.le_of_eq (by ac_rfl)))

theorem bound {a b : Nat} (hn : 1 ≤ n)
    (h : a*((12*t.k)^(n+1)*2^n) ≤ b*(t.u+3*t.v)^(n+1))
    {L R : List (Box d)} {p : Query d} (hd : Double L) (hr : Represents p L R) :
    a^size p * (2^d)^n ≤ b^size p * (d+1)^(n+1) * L.length^n * R.length := by
  have he := Nat.le_trans (t.rate h p)
    (Nat.mul_le_mul_left (b^size p) (product_bound t.test hn hd hr))
  change a^size p * ((12*t.k)^(n+1)*2^n)^d ≤
    b^size p * (((d+1)*(12*t.k)^d*L.length)^n * ((d+1)*(12*t.k)^d*R.length)) at he
  rw [Nat.mul_pow,Nat.pow_right_comm, Nat.pow_right_comm 2,
    Nat.mul_pow _ L.length n, Nat.mul_pow (d+1) _ n,Nat.pow_succ ((12*t.k)^d)] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos
    (show 0 < 12*t.k by have := t.positive; omega) (n:=d)) (n:=n+1))
  rw [Nat.pow_succ ((12*t.k)^d),Nat.pow_succ (d+1)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans he (Nat.le_of_eq (by ac_rfl)))

end Tilt
end Ternary.Projection
