import Ternary.IrisSplit

/-! The obstruction is not confined to abstract second moments.
Without minimal dimension, excluding exponential concentration in
all one-unit violations is equivalent to the original problem. -/
namespace Ternary.Iris
open DawnMix
set_option maxHeartbeats 2800000
variable {b d j : Nat}

def Everywhere (L : List (Box (d+3))) (j : Nat) :=
  ∀ (x : Fin (d+3)) (y : Fin (d+2)) (z : Fin (d+1)),
    2^j * L.length^2 ≤ 8 * energy (project L x y z)

theorem transfer {L : List (Box (d+3))} (h : 2^j * L.length^2 ≤ energy L) :
    Everywhere L j :=
  fun x y z => Nat.le_trans h (sandwich L x y z).2

private theorem cost (a b j : Nat) (p : a < 2^b) (q : b ≤ j) :
    a*(4^(6*j)+3^(6*j)) < 2^(b+6*j+6*j) := by
  have g : 2^b*3^(6*j) ≤ 4^(6*j) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) q))
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) j
  have w := Nat.mul_lt_mul_of_pos_right p (by exact Nat.pow_pos (by decide) : 0<3^(6*j))
  have t := Nat.mul_le_mul_right (4^(6*j)) (show a+1 ≤ 2^b from p)
  rw [Nat.add_assoc,Nat.pow_add,Nat.pow_add (2:Nat) (6*j),←Nat.mul_pow]
  change _ < 2^b*4^(6*j)
  grind

private theorem liftRate (b j : Nat) (l : b ≤ j) :
    2^j * (2^(b+6*j+6*j))^2 ≤ 24^(6*j) := by
  have a : 2^j*4^b*16^(6*j) ≤ 24^(6*j) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left (2^j) (Nat.pow_le_pow_right (by decide : 0<4) l)))
    rw [Nat.pow_mul,Nat.pow_mul 24,←Nat.mul_pow,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) j
  rw [Nat.add_assoc,Nat.pow_add,Nat.pow_add (2:Nat) (6*j),←Nat.mul_pow,
    Nat.mul_pow,Nat.pow_two (2^b),Nat.pow_two (4^(6*j)),←Nat.mul_pow,←Nat.mul_pow,
    ←Nat.mul_assoc]
  exact a

private def point : (b : Nat) → Point b
  | 0 => ()
  | b+1 => (0,point b)

theorem propagate {B : List (Box b)} (p : Double B) (short : B.length < 2^b) (l : b ≤ j) :
    ∃ K : List (Box (b+6*j+6*j)), Double K ∧ K.length+1=2^(b+6*j+6*j) ∧
      2^j*K.length^2 ≤ energy K := by
  obtain ⟨h,m,f⟩ := spike p (6*j)
  have c := cost _ _ _ short l
  obtain ⟨K,g,k,u⟩ := minusOne h (by omega)
  have ne : 1 ≤ B.length := by
    cases B with
    | nil => have := p (point b);contradiction
    | cons => simp
  refine ⟨K,g,k,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show K.length ≤ 2^(b+6*j+6*j) by omega) 2))
  exact Nat.le_trans (liftRate b j l) (Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos ne)) (Nat.le_trans f u))

/-- Explicit large ordinary covers close to the threshold from above
in the sense of the stated upper bound, with no hypothesis on Floor. -/
theorem examples {k : Nat} (kp : 2 ≤ k) (hj : 2^k ≤ j) :
    ∃ K : List (Box (j+6*j+6*j)), Double K ∧ 2^(j+6*j+6*j) ≤ K.length ∧
      (2*k-3)*K.length ≤ (2*k-2)*2^j*(4^(6*j)+3^(6*j)) ∧
      2^j*K.length^2 ≤ energy K := by
  obtain ⟨a,s,u⟩ := CometBuild.build kp hj
  obtain ⟨L,p,z⟩ := s.sound
  have v : (2*k-3)*L.length ≤ (2*k-2)*2^j := by
    rw [z,Nat.mul_add,show 2*k-2=(2*k-3)+1 by omega,Nat.succ_mul (2*k-3)]
    exact Nat.add_le_add_left u _
  obtain ⟨h,m,_⟩ := spike p (6*j)
  refine ⟨_,h,?_,?_,?_⟩
  · have eq : 2^(j+6*j+6*j) = 2^j*4^(6*j) := by
      rw [Nat.add_assoc,Nat.pow_add,Nat.pow_add (2:Nat) (6*j),←Nat.mul_pow]
    rw [eq]
    have := Nat.mul_le_mul_left L.length (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (6*j))
    have := Nat.mul_le_mul_right (4^(6*j)) (show 2^j ≤ L.length by omega)
    change 2^j*4^(6*j) ≤ _
    grind
  · have := Nat.mul_le_mul_right (4^(6*j)+3^(6*j)) v
    have := Nat.mul_le_mul_left (2*k-3) (Nat.le_of_eq m)
    grind
  have w := growth p (6*j)
  have lj : 1 ≤ j := Nat.le_trans (Nat.pow_pos (by decide)) hj
  have r : 4*2^(6*j)*2^j ≤ 3^(6*j) := by
    have t : 4 ≤ 4^j := Nat.le_trans (show 4 ≤ 4^1 by decide)
      (Nat.pow_le_pow_right (by decide) lj)
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t))
    rw [Nat.pow_mul,Nat.pow_mul 3,←Nat.mul_pow,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) j
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*2^(6*j) from Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ r) w

def Test (cut : Nat) :=
  ∀ (d j : Nat), cut ≤ j → d+3 ≤ 13*j →
    ∀ L : List (Box (d+3)), Double L → Everywhere L j → L.length+1 ≠ 2^(d+3)

private theorem reindex {D : Nat} (h : 3 ≤ D) (le : D ≤ 13*j)
    (ex : ∃ K : List (Box D), Double K ∧ K.length+1=2^D ∧ 2^j*K.length^2 ≤ energy K)
    {cut : Nat} (low : cut ≤ j) (s : Test cut) : False := by
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at e
  subst D
  obtain ⟨K,p,m,w⟩ := ex
  exact s r j low le K p (transfer w) m

theorem equivalence (cut : Nat) : (∀ b, Floor b) ↔ Test cut := by
  constructor
  · intro h d j _ _ L p _ e
    have := ordinary_of_floor (h _) L p;omega
  intro t
  apply DawnMix.equivalence.mp
  intro b L p
  apply Nat.le_of_not_gt
  intro e
  let j := cut+b+1
  exact reindex (by unfold j;omega) (by unfold j;omega)
    (propagate p e (j:=j) (by unfold j;omega)) (by unfold j;omega) t

end Ternary.Iris
