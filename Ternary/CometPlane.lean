import Ternary.BeaconCutWitness

/-! Lift a parity certificate on a single fibre to arbitrary dimension,
or peel one common forced box before evaluating any chosen fibre bounds. -/
namespace Ternary.CometPlane
open Active Chart Lower SupportCode AuroraDense BeaconCut
open scoped Classical
variable {n d k : Nat}
set_option maxHeartbeats 3000000


def Rep (q : Window d → Nat) (L : List (Box d)) :=
  ∀ y, q y % 2 = count L y % 2

def Cert (q : Window d → Nat) (k : Nat) := ∀ L, Rep q L → k ≤ L.length

def scar (q : Window d → Nat) (b : Box d) := fun y => q y + oddHit y b

theorem monotone {q : Window d → Nat} {m : Nat} (a : Cert q k) (le : m ≤ k) :
    Cert q m := fun _ u => Nat.le_trans le (a _ u)

theorem profileRep (L : List (Box d)) : Rep (profile L) L := by
  intro y
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold profile count at ih ⊢
    rw [total_cons,total_cons]
    unfold oddHit at ih ⊢;omega

theorem remove {L : List (Box d)} {y : Window d} (h : count L y % 2 = 1) :
    ∃ b : Box d, oddHit y b = 1 ∧ ∃ R : List (Box d), L.length = R.length + 1 ∧
    ∀ z, count L z = count R z + oddHit z b := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    by_cases e : oddHit y b = 1
    · refine ⟨b,e,L,rfl,fun z => ?_⟩
      simp [count,Nat.add_comm]
    have z : oddHit y b = 0 := by unfold oddHit at *;omega
    have k : count L y % 2 = 1 := by simpa [count,z] using h
    obtain ⟨c,m,R,l,p⟩ := ih k
    refine ⟨c,m,b::R,by simp [l],fun v => ?_⟩
    have t := p v
    unfold count at *
    simp [t,Nat.add_assoc]

theorem peel {q : Window d → Nat} {y : Window d} (p : q y % 2 = 1)
    (s : ∀ b, oddHit y b = 1 → Cert (scar q b) k) :
    Cert q (k+1) := by
  intro L h
  obtain ⟨b,m,R,l,t⟩ := remove ((h y).symm.trans p)
  rw [l];apply Nat.succ_le_succ;apply s b m R
  intro z;have := h z;rw [t] at this;unfold scar;omega

theorem combine {q : Window (n+1) → Nat} (i : Fin (n+1)) (p : Cut → Nat)
    (s : ∀ u, Cert (fun y => q (extendAt y i u)) (p u))
    (r : 2*k ≤ sum4 p + 1) : Cert q k := by
  intro L h
  have a (u) : p u ≤ (oddSlice L i u).length := by
    apply s u;intro y;rw [oddSlice_count];exact h _
  have b := oddSlice_sizes L i
  have := a none;have := a (some 0);have := a (some 1);have := a (some 2)
  simp only [sum4,sum3] at b r
  omega

def weight (q : Window d → Nat) := census 1 1 (fun x => q x % 2)
def ceiling (q : Window d → Nat) := (weight q + (2^d-1))/2^d

theorem weightCert (q : Window d → Nat) : Cert q (ceiling q) := by
  intro L h
  have a : weight q ≤ 2^d * L.length :=
    Nat.le_trans (tariff_mass q) (Nat.mul_le_mul_left _ (tariff_le L q h))
  rw [ceiling,Nat.div_le_iff_le_mul (Nat.two_pow_pos d),Nat.mul_comm L.length]
  have := Nat.two_pow_pos d;omega

def planes (q : Window (n+1) → Nat) :=
  sum4 (fun u => ceiling (d:=n) (fun y => q (u,y)))

theorem price (q : Window (n+1) → Nat) : Cert q ((planes q + 1)/2) := by
  refine combine 0 (fun u => ceiling (d:=n) (fun y => q (u,y))) ?_ ?_
  · intro u
    have e : (fun y : Window n => q (extendAt y 0 u)) = (fun y => q (u,y)) := by
      funext y;cases n <;> rfl
    rw [e];apply weightCert
  all_goals unfold planes;omega

theorem strengthened {q : Window (n+1) → Nat} {y : Window (n+1)} (p : q y % 2 = 1)
    (c : ∀ b, oddHit y b = 1 → 2*k ≤ planes (scar q b)+1) : Cert q (k+1) := by
  apply peel p
  intro b m;apply monotone (price _);have := c b m;omega

end Ternary.CometPlane
