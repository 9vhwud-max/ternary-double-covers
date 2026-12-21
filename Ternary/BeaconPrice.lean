import Ternary.BeaconInventory
import Ternary.CarrierCatalogue

namespace Ternary.Beacon
open Active Active.Refine Stream Lower Chart SupportCode
open Active.Refine.Foot Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2200000
variable {d : Nat} {L : List (Box d)} {i : Fin d} {r : Nat} {x : Window d}

def overlapSize (s t : Side) := sum4 fun u => (overlap u s % 2)*(overlap u t % 2)

private theorem headMark (b : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b = (overlap u b.1%2) * oddHit x b.2 := by
  change overlap u b.1 * vol x b.2 % 2 = _
  rw [Nat.mul_mod]
  unfold oddHit
  rcases (show overlap u b.1%2=0 ∨ overlap u b.1%2=1 by omega) with q|q <;> simp [q]

theorem together (b c : Box (d+1)) :
    jointSize b c = overlapSize b.1 c.1 * jointSize b.2 c.2 := by
  unfold jointSize
  have p (x : Window d) (u : Cut) :
      oddHit (d:=d+1) (u,x) b * oddHit (d:=d+1) (u,x) c =
        ((overlap u b.1%2)*(overlap u c.1%2)) * (oddHit x b.2*oddHit x c.2) := by
    rw [headMark,headMark c];ac_rfl
  rw [census,←census_mul]
  apply congrArg (census 1 1)
  funext x
  simp only [p,overlapSize,sum4,sum3,Nat.one_mul,Nat.add_mul]

theorem pairDiscount (b c : Box d) : 2^dist b c*jointSize b c ≤ 2^d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have z : ∀ s t, 2^(if s=t then 0 else 1)*overlapSize s t ≤ 2 := by
      intro s t
      cases s with
      | one a | omitOne a =>
        cases t with
        | one b | omitOne b => revert a b;decide
    have q := Nat.mul_le_mul (z b.1 c.1) (ih b.2 c.2)
    rw [show dist b c = (if b.1=c.1 then 0 else 1) + dist b.2 c.2 by rfl,
      together,Nat.pow_add,Nat.pow_succ,Nat.mul_comm _ 2]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) q

theorem fourDiff {b c : Box d} (e : 6 < sumI (Stream.ends L r b c)) : 4 ≤ dist b c := by
  have u : sumI (Stream.ends L r b c) ≤ 2*dist b c := by
    unfold dist;rw [←sumI_mul];apply sumI_mono;intro i
    by_cases q : axis b i = axis c i
    · simp [Stream.ends,q]
    simp [Stream.ends,q]
    have bit (s : Side) : isPair s ≤ 1 := by cases s <;> simp [isPair]
    have := bit (axis b i);have := bit (axis c i)
    split <;> omega
  omega

variable {F : Box d → Nat} {G : Box d → Box d → Nat}

def Needed (L : List (Box d)) (G : Box d → Box d → Nat) :=
  ∀ b ∈ L, ∀ c ∈ L, G b c ≠ 0 → ∃ r, 6 < sumI (Stream.ends L r b c)

theorem discount (L : List (Box d)) (F : Box d → Nat) (n : Needed L G) :
    16*expense L F G ≤ 2^d*(16*total L F + duos L G) := by
  have k (U : List (Box d)) (sub : ∀ b ∈ U, b ∈ L) :
      16*duos U (fun b c => jointSize b c*G b c) ≤ 2^d*duos U G := by
    induction U with
    | nil => simp [duos]
    | cons b U ih =>
      have m := ih (fun c u => sub c (List.mem_cons_of_mem _ u))
      rw [duos,duos,Nat.mul_add,Nat.mul_add]
      apply Nat.add_le_add _ m
      rw [←total_scale,←total_scale]
      apply total_le;intro c u
      by_cases e : G b c = 0
      · simp [e]
      obtain ⟨r,a⟩ := n b (sub b (List.mem_cons_self ..)) c (sub c (List.mem_cons_of_mem _ u)) e
      have z : 16 ≤ 2^dist b c := Nat.pow_le_pow_right (by decide : 0 < 2) (fourDiff a)
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ z) (pairDiscount b c))
  rw [expense,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm 16]
  exact Nat.add_le_add_left (k L (fun _ m => m)) _

theorem ninetySix (h : Double L) (a : Fees L F G) (n : Needed L G)
    (s : 16*total L F + duos L G < 96) : 2^d ≤ L.length := by
  apply Nat.le_of_not_gt;intro bad
  have c := unrestricted h a
  have y := discount L F n
  have l := Nat.mul_lt_mul_of_pos_left s (Nat.two_pow_pos d)
  rw [Nat.mul_comm _ 96] at l
  have k := Nat.mul_le_mul_left (2^d) (show L.length+1 ≤ 2^d from bad)
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_pow,show 2*2=4 by rfl] at k
  omega

end Ternary.Beacon
