import Ternary.FreeCut

/-! Charge low-rank incidences at every window, not just ones with an
empty star. Truncation to three pairs prevents a competing local bill. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Boost
open Dual Lower Chart SupportCode Joint
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Pair d)} {x : Window d}

def low (x : Window d) (b : Box d) := if pairs b ≤ 3 then oddHit x b else 0
def light (L : List (Box d)) (x : Window d) := total L (low x)
def hits (L : List (Box d)) (i : Fin d) (x : Window d) :=
  total L (fun b => low x b * isPair (axis b i))
def tallyRate (L : List (Box d)) (x : Window d) :=
  total L (fun b => oddHit x b * rate b)
def received (f : Fin d → Window d → Nat) (x : Window d) :=
  sumI fun i => if axis x i = none then sum3 (fun v => f i (child x i v)) else 0
def bonus (L : List (Box d)) (x : Window d) := 3 * light L x + received (hits L) x - 6
def gain (L : List (Box d)) := census 1 1 (bonus L)
noncomputable def topup (L : List (Box d)) (i : Fin d) (x : Window d) :=
  (2 - light L x) * bit L x i

theorem light_small (cov : Double L) (m : light L x ≠ 0) :
    deg L x ≤ 3 ∧ light L x ≤ count L x := by
  have e : ∃ b ∈ L, low x b ≠ 0 := by
    apply Classical.byContradiction; intro no
    have h : light L x ≤ total L (fun _ => 0) :=
      total_le L _ _ (fun b a => Nat.le_of_eq (Classical.byContradiction (fun t => no ⟨b,a,t⟩)))
    rw [total_const] at h; omega
  obtain ⟨b,h,v⟩ := e
  have p : pairs b ≤ 3 ∧ oddHit x b = 1 := by
    unfold low oddHit at *; split at v <;> omega
  exact ⟨Nat.le_trans (physical cov (Carrier.marked.mpr ⟨h,p.2⟩)) p.1,
    total_le L _ _ (fun b _ => by unfold low; split <;> omega)⟩

theorem alloc (L : List (Box d)) (x : Window d) :
    tallyRate L x + sumI (fun i => hits L i x) = 3 * light L x := by
  unfold tallyRate hits light
  rw [sumI_swap,← total_plus,← total_scale]
  apply congrArg (total L); funext b
  rw [sumI_mul,sumI_pairs]
  unfold low rate; split
  · rename_i h
    rw [← Nat.mul_add,Nat.sub_add_cancel h,Nat.mul_comm]
  · rename_i h
    simp [Nat.sub_eq_zero_of_le (show 3 ≤ pairs b by omega)]

theorem active_cost (cov : Double L) (i : Fin d) (a : bit L x i ≠ 0) :
    hits L i x = light L x := by
  apply Nat.le_antisymm <;> apply total_le <;> intro b m
  · cases axis b i <;> simp [isPair]
  by_cases z : low x b = 0
  · simp [z]
  have p : oddHit x b = 1 := by unfold low oddHit at *; split at z <;> omega
  have h := Carrier.marked.mpr ⟨m,p⟩
  rw [(complete cov a h h).1,Nat.mul_one]; omega

theorem hole_price (cov : Double L) (z : count L x = 0) :
    6 ≤ received (hits L) x + received (topup L) x := by
  obtain ⟨i,u,o⟩ := Cascade.starred cov z
  have h := odd_unique cov i x o
  have t : put x i none = x := by rw [←u,put_back]
  have atNone : emptyAt L (put x i none) = 1 := by simp [emptyAt,t,z]
  simp only [allAt,sum4,sum3,atNone] at h
  have pay (v : Fin 3) : 2 ≤ hits L i (child x i v) + topup L i (child x i v) := by
    have s : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    have n : count L (child x i v) ≠ 0 := by
      unfold child emptyAt at *
      rcases s with rfl|rfl|rfl <;> intro bad <;> simp [bad] at h <;> omega
    have e : bit L (child x i v) i = 1 := by
      unfold bit
      exact ite_eq_left ⟨by unfold child; rw [field_self]; exact o,by rw [undo_child _ _ _ u,z],n⟩
    rw [active_cost cov i (by omega),topup,e,Nat.mul_one]; omega
  unfold received
  rw [← sumI_add]
  apply Nat.le_trans _ (sumI_ge _ i)
  simp only [u,ite_true,sum3]
  have := pay 0; have := pay 1; have := pay 2; omega

theorem boost_price (cov : Double L) (idx : Index L D) (x : Window d) :
    6 + bonus L x + tallyRate L x + sumI (fun i => hits L i x) + sumI (fun i => topup L i x) ≤
    6 * count L x + 2 * total D (billAt L x) + received (hits L) x + received (topup L) x := by
  have a := alloc L x
  have u : sumI (fun i => topup L i x) = (2 - light L x) * deg L x := sumI_mul _ _
  unfold bonus
  by_cases m : light L x = 0
  · rw [m] at u
    by_cases z : count L x = 0
    · have := hole_price cov z
      have f : deg L x = 0 := by
        have g (i) : bit L x i = 0 := by simp [bit,z]
        rw [deg,funext g,sumI_zero]
      rw [f] at u; omega
    have := hub cov idx z; omega
  have e := light_small cov m
  have h : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  by_cases v : light L x = 1
  · rw [v] at u; omega
  rw [Nat.sub_eq_zero_of_le (by omega : 2 ≤ light L x)] at u; omega

end Ternary.Active.Refine.Foot.Offset.Free.Boost
