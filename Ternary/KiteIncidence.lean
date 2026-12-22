import Ternary.JadeDist
import Ternary.EmberLiftSeven

/-! Charge even the *union* of all conflicts at a mask, using only
actual ordinary intersections. No assumption of optimality or dimension
minimality is needed. -/
namespace Ternary.Kite
open Active Active.Refine Lower Chart SupportCode Beacon DawnMix
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box d)} {b c : Box d}

def shared (M : List (Box d)) (x : Window d) := if 2 ≤ count M x then 1 else 0
def exposure (M : List (Box d)) (b : Box d) :=
  census 1 1 (fun x => shared M x * oddHit x b)
def risk (M : List (Box d)) := total M (exposure M)

theorem book (M : List (Box d)) :
    risk M = census 1 1 (fun x => shared M x * count M x) := by
  unfold count
  simp only [←total_scale]
  exact (census_total 1 1 M (fun x b => shared M x*oddHit x b)).symm

theorem parity (h : Mixed A M) (x : Window d) :
    (CometCore.bit A x + count M x)%2 = 1 := by
  have e := mass_two x
  rw [←funext h,mass_add,mass_mul,mass_tally,mass_tally] at e
  have a : count M x%2 = total M (vol x)%2 := CometInd.totalMod _ _
  unfold CometCore.bit;omega

/-- Equality of the scalar budget at a congested window requires exactly
three marked masks there and an even ordinary half-trace. -/
theorem account (h : Mixed A M) (x : Window d) :
    2*(shared M x * count M x)+3 ≤ 3*(CometCore.bit A x+count M x) := by
  have := parity h x
  unfold shared; split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega

theorem joint (h : Mixed A M) :
    2*risk M + 3*(2^d*2^d) ≤ 3*(CometCore.weight A + 2^d*M.length) := by
  have t := census_mono 1 1 (account h)
  rw [census_add,census_mul,census_const,census_mul,census_add,census_count,
    show 1+3*1=2*2 by rfl,Nat.mul_pow,←book] at t
  exact t

theorem budget (h : Mixed A M) {g : Nat} (e : A.length+M.length+g ≤ 2^d) :
    2*risk M + 2^d*(2*A.length+3*g) ≤ 2^d*CometInd.edges A := by
  have := CometCore.density (EmberLift.twice h)
  have := joint h
  have := Nat.mul_le_mul_left (2^d) e
  grind

theorem sparse (h : Mixed A M) {g : Nat} (e : A.length+M.length+g ≤ 2^d) :
    4*risk M + 2^d*(5*A.length+6*g) ≤ 2^d*(A.length*A.length) := by
  have := budget h e
  have := Nat.mul_le_mul_left (2^d) (EmberLift.tight A).1
  grind

private theorem two {α : Type} {b c : α} {L : List α} (hb : b ∈ L) (hc : c ∈ L)
    (p : b ≠ c) (f : α → Nat) : f b+f c ≤ total L f := by
  have one {b : α} {R : List α} (e : b ∈ R) : f b ≤ total R f := by
    induction R with
    | nil => simp at e
    | cons a R ih =>
      rw [total_cons]
      rcases List.mem_cons.mp e with rfl|u
      · omega
      have := ih u;omega
  induction L with
  | nil => simp at hb
  | cons a L ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hb with rfl|u
    · have := one ((List.mem_cons.mp hc).resolve_left (Ne.symm p));omega
    rcases List.mem_cons.mp hc with rfl|v
    · have := one u;omega
    have := ih u v;omega

theorem covered (hb : b ∈ M) (hc : c ∈ M) (ne : b ≠ c) :
    jointSize b c ≤ exposure M b := by
  apply census_mono;intro x
  have u : oddHit x b+oddHit x c ≤ count M x := two hb hc ne _
  unfold shared oddHit at *
  rcases (show vol x b%2=0 ∨ vol x b%2=1 by omega) with a|a <;>
    simp only [a,Nat.one_mul,Nat.zero_mul,Nat.mul_one,Nat.mul_zero] at * <;> first | omega | split <;> omega

/-- Exact size for live pairs, independent of their side types. -/
theorem exactJoint (b c : Box d) (p : 0 < jointSize b c) :
    2^(dist b c)*jointSize b c = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have z (s t : Side) (a : 0 < overlapSize s t) :
        2^(if s=t then 0 else 1)*overlapSize s t = 2 := by
      cases s with
      | one i | omitOne i =>
        cases t with
        | one j | omitOne j => revert i j; decide
    rw [together] at p
    have u := z b.1 c.1 (Nat.pos_of_mul_pos_right p)
    have t := ih b.2 c.2 (Nat.pos_of_mul_pos_left p)
    rw [show dist b c = (if b.1=c.1 then 0 else 1) + dist b.2 c.2 by rfl,
      together,Nat.pow_add,Nat.pow_succ]
    grind

theorem separated {r : Nat} (hb : b ∈ M) (hc : c ∈ M) (ne : b ≠ c)
    (small : 2^r*exposure M b < 2^d) (p : 0 < jointSize b c) : r < dist b c := by
  apply Nat.lt_of_not_ge;intro no
  have u := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) no) (covered hb hc ne)
  rw [exactJoint _ _ p] at u
  omega

end Ternary.Kite
