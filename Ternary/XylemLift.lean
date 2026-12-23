import Ternary.XylemNear

/-! Eight prices lifted simultaneously over the fifteen four-faces.
The last two multiplicities can be eliminated by mass and volume. -/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
open Joint

theorem sum5 (L : List (Box 5)) (f : Nat → Nat) :
    total L (fun b => f (pairs b)) =
    f 0*C L 0 + f 1*C L 1 + f 2*C L 2 + f 3*C L 3 + f 4*C L 4 + f 5*C L 5 := by
  unfold C
  simp only [← total_scale, ← total_plus]
  apply congrArg (total L)
  funext b
  have := pairs_le b
  have hx : pairs b = 0 ∨ pairs b = 1 ∨ pairs b = 2 ∨
      pairs b = 3 ∨ pairs b = 4 ∨ pairs b = 5 := by omega
  rcases hx with e|e|e|e|e|e <;> simp [e]

theorem size5 (L : List (Box 5)) :
    C L 0 + C L 1 + C L 2 + C L 3 + C L 4 + C L 5 = L.length := by
  simpa only [total_const,Nat.one_mul] using (sum5 L (fun _ => 1)).symm

theorem vol5 {L : List (Box 5)} (h : Double L) :
    C L 0 + 2*C L 1 + 4*C L 2 + 8*C L 3 + 16*C L 4 + 32*C L 5 = 486 := by
  have eq := Chart.volume h
  rw [sum5 L (fun j => 2^j)] at eq
  simp only [Nat.pow_zero,Nat.one_mul] at eq
  exact eq

theorem lift4 (p q r s z : Nat) (which : ∀ a b c t, Rates a b c t → z ≤ p*a+q*b+r*c+s*t)
    {L : List (Box 5)} (h : Double L) :
    15*z ≤ (5*p)*C L 0 + (4*q+2*p)*C L 1 + (3*r+4*q)*C L 2 +
      (2*s+6*r)*C L 3 + (8*s)*C L 4 := by
  let w : Nat → Nat := fun k => [p,q,r,s,0].getD k 0
  have lo (A : List (Box 4)) (ha : Double A) : z ≤ total A (fun b => w (pairs b)) := by
    rw [rank_table A w]
    change z ≤ c40 (table A)*p + c41 (table A)*q + c42 (table A)*r +
      c43 (table A)*s + c44 (table A)*0
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_comm _ p,Nat.mul_comm _ q,
      Nat.mul_comm _ r,Nat.mul_comm _ s]
    exact which _ _ _ _ (rates ha)
  have hi := lift_cost w z lo L h
  rw [sum5 L (fun k => (5-k)*w k + 2*k*w (k-1))] at hi
  change 15*z ≤ (5*p+0*p)*C L 0 + (4*q+2*p)*C L 1 + (3*r+4*q)*C L 2 +
      (2*s+6*r)*C L 3 + (1*0+8*s)*C L 4 + (0*0+10*0)*C L 5 at hi
  simpa only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using hi

def Cone5 (m a b c t : Nat) : Prop :=
  1539+24*a+20*b+17*c+12*t ≤ 48*m ∧
  870 ≤ 65*a+66*b+52*c+24*t ∧
  10170+175*a+142*b+116*c+80*t ≤ 320*m ∧
  6174 ≤ 128*m+21*a+42*b+52*c+40*t ∧
  45234+789*a+618*b+484*c+328*t ≤ 1408*m ∧
  75942+127*a ≤ 1664*m+258*b+500*c+424*t ∧
  109062+1327*a+734*b+332*c+184*t ≤ 2944*m ∧
  138618+1233*a+418*b ≤ 3456*m+140*c+216*t

theorem cone5 {L : List (Box 5)} (h : Double L) :
    Cone5 L.length (C L 0) (C L 1) (C L 2) (C L 3) := by
  have hx := size5 L
  have hy := vol5 h
  unfold Cone5
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have := lift4 9 8 6 6 108 (fun _ _ _ _ w => w.1) h
    lia
  · have := lift4 13 10 4 0 58 (fun _ _ _ _ w => w.2.1) h
    lia
  · have := lift4 27 26 20 20 354 (fun _ _ _ _ w => w.2.2.1) h
    lia
  · have := lift4 29 26 20 8 282 (fun _ _ _ _ w => w.2.2.2.1) h
    lia
  · have := lift4 115 118 92 88 1590 (fun _ _ _ _ w => w.2.2.2.2.1) h
    lia
  · have := lift4 297 306 244 104 3378 (fun _ _ _ _ w => w.2.2.2.2.2.1) h
    lia
  · have := lift4 305 354 276 184 4290 (fun _ _ _ _ w => w.2.2.2.2.2.2.1) h
    lia
  · have := lift4 423 494 396 216 5742 (fun _ _ _ _ w => w.2.2.2.2.2.2.2) h
    lia

theorem first_exclusions {L : List (Box 5)} (h : Double L) (hl : L.length = 41) :
    (C L 0,C L 1,C L 2,C L 3) ≠ (0,3,12,4) ∧
    (C L 0,C L 1,C L 2,C L 3) ≠ (0,5,9,5) ∧
    (C L 0,C L 1,C L 2,C L 3) ≠ (0,3,14,1) := by
  have hh := (cone5 h).2.2.2.1
  simp only [ne_eq,Prod.mk.injEq]
  omega

end Ternary.Xylem
