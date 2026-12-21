import Ternary.BeaconCross

namespace Ternary.Beacon
open Active Active.Refine Stream Lower Chart SupportCode
open Active.Refine.Foot Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2200000
variable {d : Nat} {L : List (Box d)} {i : Fin d} {r : Nat} {x : Window d}

variable {F : Box d → Nat} {G : Box d → Box d → Nat}

/-- A fee on each vertex and on each oriented-by-list-order edge.
Only actual co-marks matter. -/
def Fees (L : List (Box d)) (F : Box d → Nat) (G : Box d → Box d → Nat) :=
  ∀ x, ∀ b ∈ atPoint L x, ∀ c ∈ atPoint L x, ∀ r,
    sumI (Stream.ends L r b c) ≤ 6 + F b + F c + G b c

def rent (L : List (Box d)) (F : Box d → Nat) (G : Box d → Box d → Nat) (x : Window d) :=
  total (atPoint L x) F + duos (atPoint L x) G / (count L x - 1)

theorem comparison {α : Type} (U : List α) (p : α → Nat) (G D : α → α → Nat)
    (h : ∀ b ∈ U, ∀ c ∈ U, D b c ≤ p b + p c + G b c) :
    duos U D ≤ (U.length-1)*total U p + duos U G := by
  induction U with
  | nil => simp [duos]
  | cons t A ih =>
    have r := ih (fun b m c n => h b (by simp [m]) c (by simp [n]))
    have e := total_le A (D t) (fun c => p t + p c + G t c)
      (fun c m => h t (by simp) c (by simp [m]))
    rw [total_plus,total_plus,total_const,Nat.mul_comm (p t)] at e
    rw [Nat.sub_mul,Nat.one_mul] at r
    simp only [duos,List.length_cons,Nat.add_sub_cancel,total_cons,Nat.mul_add]
    cases A with
    | nil => simp [duos]
    | cons u A =>
      have := Nat.le_mul_of_pos_left (total (u::A) p) (by simp : 0 < (u::A).length)
      omega

theorem localRent (h : Double L) (a : Fees L F G) (r : Nat) (x : Window d) :
    pressure L r x ≤ 3*count L x + rent L F G x := by
  by_cases n : count L x = 0
  · rw [vanishes n];omega
  have c : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  have pos : 0 < count L x - 1 := by omega
  have p := comparison (atPoint L x) (fun b => 3 + F b) G
    (fun b c => sumI (Stream.ends L r b c)) (fun b m c n => by
      have := a x b m c n r;omega)
  rw [total_plus,total_const,point_size] at p
  have u := Nat.le_trans (completeGraph h r x) p
  unfold rent
  rw [←Nat.add_assoc,←Nat.sub_le_iff_le_add',Nat.le_div_iff_mul_le pos,
    Nat.mul_comm, Nat.mul_sub]
  omega

theorem localBound (h : Double L) (a : Fees L F G) :
    6*4^d + 6*census 1 1 (heavy L) +
      3*census 1 1 (fun x => count L x - 4) + 6*census 1 1 (idle L) ≤
      6*(2^d*L.length) + census 1 1 (rent L F G) := by
  let B (x : Window d) := 3*count L x + rent L F G x - 6*idle L x
  have p : Budget L B := by
    intro r x
    have a0 : Budget L (fun y => 3*count L y + rent L F G y) := by
      apply Stream.test _ (localRent h a)
      intro y e
      have c : count L y % 4 + 2*carry L y = 2 := carry_formula h y
      omega
    by_cases e : count L x ≠ 0 ∧ ∀ s, pressure L s x = 0
    · simp [e.2 r]
    simpa [B,idle,e] using a0 r x
  have b (x : Window d) :
      B x + 6 + 6*heavy L x + 3*(count L x-4) + 6*idle L x =
      6*count L x + rent L F G x + 6*emptyAt L x := by
    have c : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    unfold B Stream.heavy idle emptyAt;split <;> split <;> split <;> omega
  have u := congrArg (census 1 1) (funext b)
  simp only [census_add,census_mul,census_count,census_const,show 1+3*1=4 by rfl] at u
  have v := Stream.global h p
  unfold holes at v;omega

end Ternary.Beacon
