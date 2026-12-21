import Ternary.BoostTotal

/-! The received amount counts precisely two endpoints for each low-rank edge. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Boost
open Dual Lower Chart SupportCode Joint
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Pair d)} {x : Window d}


def edges2 (L : List (Box d)) (x : Window d) :=
  total L (fun b => if pairs b ≤ 3 then vol x b / 2 % 2 else 0)

private def ticket (x : Window d) (b : Box d) (i : Fin d) :=
  if axis x i = none then
    sum3 (fun v => oddHit (child x i v) b * isPair (axis b i)) else 0

private theorem head (x : Window (d+1)) (b : Box (d+1)) :
    ticket x b 0 = if overlap x.1 b.1 = 2 then 2 * oddHit x.2 b.2 else 0 := by
  change (if x.1 = none then sum3 (fun v => oddHit (d:=d+1) (some v,x.2) b *
    isPair b.1) else 0) = _
  cases h : b.1 with
  | one v =>
    have a : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    cases e : x.1 with
    | none => rcases a with rfl|rfl|rfl <;> simp [isPair,sum3,overlap,Side.hit]
    | some w => simp [overlap,Side.hit]; split <;> simp
  | omitOne v =>
    have a : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    cases e : x.1 with
    | none =>
      rcases a with rfl|rfl|rfl <;>
        simp [sum3,oddHit,vol,h,isPair,overlap,Side.hit] <;> omega
    | some w => simp [overlap,Side.hit]; split <;> simp

private theorem tail (x : Window (d+1)) (b : Box (d+1)) (i : Fin d) :
    ticket x b i.succ = if overlap x.1 b.1 = 1 then ticket x.2 b.2 i else 0 := by
  change (if axis x.2 i = none then
    sum3 (fun v => oddHit (d:=d+1) (x.1,child x.2 i v) b * isPair (axis b.2 i)) else 0) = _
  rcases overlap_cases x.1 b.1 with e|e|e <;> simp [ticket,sum3,oddHit,vol,e]

private theorem two (x : Window d) (b : Box d) :
    sumI (ticket x b) = 2 * (vol x b / 2 % 2) := by
  induction d with
  | zero => simp [sumI,vol]
  | succ d ih =>
    rw [sumI,head,vol]
    have t := ih x.2 b.2
    rcases overlap_cases x.1 b.1 with e|e|e <;>
      simp [tail,e,sumI_zero,oddHit] <;> omega

theorem receipts (L : List (Box d)) (x : Window d) :
    received (hits L) x = 2 * edges2 L x := by
  induction L with
  | nil => simp [received,hits,edges2,sumI_zero,sum3]
  | cons b L ih =>
    have t (i : Fin d) :
        (if axis x i = none then sum3 (fun v => hits (b::L) i (child x i v)) else 0)
          = (if pairs b ≤ 3 then 1 else 0) * ticket x b i +
          (if axis x i = none then sum3 (fun v => hits L i (child x i v)) else 0) := by
      by_cases e : pairs b ≤ 3 <;> by_cases a : axis x i = none <;>
        simp [e,a,hits,low,ticket,sum3] <;> omega
    unfold received at *
    simp only [t,sumI_add,sumI_mul,two,ih,edges2,total_cons]
    split <;> omega

def allStar : (n : Nat) → Window n
  | 0 => ()
  | n+1 => (none, allStar n)

private theorem top (b : Box d) : vol (allStar d) b = 2 ^ pairs b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ho : overlap none b.1 = isPair b.1 + 1 := by
      cases b.1 with
      | one x | omitOne x => revert x; decide
    rw [vol,allStar]
    change overlap none b.1 * vol (allStar d) b.2 = _
    rw [ho, ih]
    cases hb : b.1 <;> simp [isPair,pairs,hb,Nat.pow_succ,Nat.mul_comm]

theorem price_first (L : List (Box d)) : 3*C L 0 + 2*C L 1 ≤ 6 + gain L := by
  have e : light L (allStar d) = C L 0 := by
    unfold light C
    apply congrArg (total L); funext b
    simp only [low,oddHit,top]
    match pairs b with
    | 0 => rfl
    | k+1 => simp [Nat.pow_succ]
  have f : edges2 L (allStar d) = C L 1 := by
    unfold edges2 C
    apply congrArg (total L); funext b
    simp only [top]
    match pairs b with
    | 0 => rfl
    | 1 => rfl
    | k+2 => simp [Nat.pow_add]; omega
  have t : bonus L (allStar d) ≤ gain L := point_lower _ _
  rw [bonus,receipts,e,f] at t; omega

end Ternary.Active.Refine.Foot.Offset.Free.Boost
