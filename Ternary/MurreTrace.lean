import Ternary.MurreEmbed

/-! Exact mark counts throughout a panel, and the converse parity necessity. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def sky : (k : Nat) → Window k
  | 0 => ()
  | k+1 => (none,sky k)

def letter : {d : Nat} → Point d → Window d
  | 0,_ => ()
  | _+1,x => (some x.1,letter x.2)

theorem vol_letter (p : Point d) (b : Box d) : vol (letter p) b = hit b p := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change b.1.hit p.1 * vol (letter p.2) b.2 = b.1.hit p.1 * hit b.2 p.2
    rw [ih]

theorem sky_mass (z : Box k) : vol (sky k) z = 2^(pairs z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : ∀ v, overlap none (Side.one v) = 1 := by decide
    have b : ∀ v, overlap none (Side.omitOne v) = 2 := by decide
    change overlap none z.1 * vol (sky k) z.2 = _
    rw [ih,pairs]
    cases z.1 <;> simp [a,b,Nat.pow_succ,Nat.mul_comm]

theorem marked (A : List (Box d)) (x : Point d) : Active.count A (letter x) = tally A x := by
  change total A (fun b => vol (letter x) b % 2) = total A (fun b => hit b x)
  apply congrArg (total A)
  funext b
  rw [vol_letter]
  rcases hit_cases b x with e|e <;> rw [e] <;> rfl

theorem marked_even {L : List (Box d)} (h : Double L) (w : Window d) :
    Active.count L w % 2 = 0 := by
  have g (A : List (Box d)) : total A (fun b => vol w b % 2) % 2 =
      total A (vol w) % 2 := by
    induction A with
    | nil => rfl
    | cons z A ih => rw [total_cons,total_cons]; omega
  change total L (fun b => vol w b % 2) % 2 = 0
  rw [g]
  have := double_mod h w
  omega

theorem marked_strip (k : Nat) (L : List (Box (d+k))) (w : Window d) :
    Active.count L (glue (sky k) w) = Active.count (strip d k L) w := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨a,b,rfl⟩ : ∃ a : Box k, ∃ b : Box d, glue a b = z := ⟨_,_,divide d k z⟩
    change vol (glue (sky k) w) (glue a b) % 2 + Active.count L (glue (sky k) w) = _
    rw [vol_glue,sky_mass,ih]
    by_cases e : pairs a = 0
    · have s : strip d k (glue a b :: L) = b :: strip d k L := by
        simp [strip,pref_glue,suffix_glue,e]
      rw [s,e,Nat.pow_zero,Nat.one_mul];rfl
    · have s : strip d k (glue a b :: L) = strip d k L := by simp [strip,pref_glue,e]
      obtain ⟨t,g⟩ := Nat.exists_eq_succ_of_ne_zero e
      rw [s,g,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
      omega

theorem iff_fit (A : List (Box d)) (k : Nat) (fit : A.length ≤ 3^(k+1)) :
    (∃ L : List (Box (d+(k+1))), Double L ∧ strip d (k+1) L = A) ↔
      ∀ y, tally A y % 2 = 0 := by
  constructor
  · rintro ⟨L,h,rfl⟩ y
    rw [← marked,← marked_strip]
    exact marked_even h _
  · exact realize A k fit

end Ternary.Murre
