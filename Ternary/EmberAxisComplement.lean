import Ternary.EmberAxis
import Ternary.EmberAxisEdit

/-! Three complementary mixed tests. Charging omissions as masks is
exact at both extreme activities, even when those regions alternate. -/
namespace Ternary.EmberAxis
open Lower DawnMix Cycle
set_option maxHeartbeats 2000000
variable {d : Nat} {L : Bag (d+1)}

def bundle (L : Bag (d+1)) (i : Fin 3) : Bag d :=
  ⟨(byUnit L i).s,(byUnit L i).m ++ (byPair L i).s ++ (byPair L i).m⟩

private theorem rule (s : Side) (i : Fin 3) :
    pairAt 0 s + pairAt 1 s + pairAt 2 s = pair s ∧
    s.hit i + pairAt i s = pair s + unitAt i s ∧
    unitAt 0 s + pairAt 0 s + (unitAt 1 s + pairAt 1 s) +
      (unitAt 2 s + pairAt 2 s) = 1 := by
  cases s with
  | one j | omitOne j => revert j i;decide

private theorem share (A : List (Box (d+1))) (i : Fin 3) (t : Point d) :
    tally (select (pairAt 0) A) t + tally (select (pairAt 1) A) t +
      tally (select (pairAt 2) A) t = tally (select pair A) t ∧
    tally (select (·.hit i) A) t + tally (select (pairAt i) A) t =
      tally (select pair A) t + tally (select (unitAt i) A) t ∧
    (select (unitAt 0) A).length + (select (pairAt 0) A).length +
      ((select (unitAt 1) A).length + (select (pairAt 1) A).length) +
      ((select (unitAt 2) A).length + (select (pairAt 2) A).length) = A.length := by
  induction A with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b A ih =>
    have e (f) : tally (select f (b::A)) t =
        f b.1 * hit b.2 t + tally (select f A) t := by
      rw [show select f (b::A) = List.replicate (f b.1) b.2 ++ select f A by simp [select],
        count_join]
      simp [tally]
    have l (f) : (select f (b::A)).length = f b.1 + (select f A).length := by simp [select]
    obtain ⟨a,g,u⟩ := rule b.1 i
    have := congrArg (· * hit b.2 t) a
    have := congrArg (· * hit b.2 t) g
    simp only [e,l,List.length_cons]
    grind

theorem sumPrice (L : Bag (d+1)) :
    price (bundle L 0) + price (bundle L 1) + price (bundle L 2) = price L := by
  have w (n) : Nonempty (Point n) := by
    induction n with
    | zero => exact ⟨()⟩
    | succ n ih => exact ⟨(0,Classical.choice ih)⟩
  obtain ⟨t⟩ := w d
  have := (share L.s 0 t).2.2
  have := (share L.m 0 t).2.2
  simp only [price,bundle,List.length_append,byUnit,byPair,scan]
  omega

def p (L : Bag (d+1)) (i : Fin 3) (t : Point d) := mass (byPair L i) t

theorem sumP (L : Bag (d+1)) (t : Point d) :
    p L 0 t + p L 1 t + p L 2 t = q L t := by
  have := (share L.s 0 t).1
  have := (share L.m 0 t).1
  simp only [p,q,P,byPair,mass,scan]
  omega

theorem formula (h : exactTwo L) (i : Fin 3) (t : Point d) :
    q L t ≤ p L i t + 2 ∧
    mass (bundle L i) t + q L t + 2*tally (byPair L i).m t = 2 + 3*p L i t := by
  have := (share L.s i t).2.1
  have := (share L.m i t).2.1
  have := sliceExact h i t
  simp only [mass,bundle,strip,p,q,P,byPair,byUnit,scan,count_join] at *
  omega

def middle (d q : Nat) := if q=1 ∨ q=2 then 2 + (2*q)*(d-1) else 0
def miss (n : Nat) := if n=0 then 1 else 0

private theorem priceMid (h : exactTwo L) (t : Point d) (m : 1 ≤ q L t ∧ q L t ≤ 2)
    (i : Fin 3) :
    penalty (bundle L i) t ≤ miss (p L i t) + (2 * p L i t) * (d-1) := by
  have a := formula h i t
  have b : 2*tally (byPair L i).m t ≤ p L i t := by unfold p mass;omega
  have u := sumP L t
  have v : p L i t ≤ q L t := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
  unfold penalty fee
  split
  · next w =>
    have : p L i t = 0 := by omega
    simp [this,miss]
  · exact Nat.le_trans (Nat.mul_le_mul_right (d-1) (by omega : mass (bundle L i) t - 2 ≤
        2*p L i t)) (Nat.le_add_left _ _)

private theorem free (h : exactTwo L) (t : Point d) (m : q L t = 0 ∨ q L t = 3)
    (i : Fin 3) : penalty (bundle L i) t = 0 := by
  have f := formula h i t
  have := (formula h 0 t).1
  have := (formula h 1 t).1
  have := (formula h 2 t).1
  have := sumP L t
  have b : 2*tally (byPair L i).m t ≤ p L i t := by unfold p mass;omega
  have small : p L i t ≤ 1 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
  have p0 : tally (byPair L i).m t = 0 := by omega
  have k : mass (bundle L i) t = 2 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
  simp [penalty,fee,k]

theorem pointCharge (h : exactTwo L) (t : Point d) :
    penalty (bundle L 0) t + penalty (bundle L 1) t + penalty (bundle L 2) t ≤
      middle d (q L t) := by
  unfold middle
  split
  · next r =>
    have a := priceMid h t (by omega)
    have b := sumP L t
    have z : miss (p L 0 t) + miss (p L 1 t) + miss (p L 2 t) ≤ 2 := by
      unfold miss;split <;> split <;> split <;> omega
    have := a 0;have := a 1;have := a 2
    rw [←b,Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.add_mul]
    omega
  · next r =>
    have := (supply h t).1
    have a := free h t (by omega)
    rw [a,a,a];exact Nat.le_refl _

theorem complementary (lo : Floor d) (h : exactTwo L) :
    3*2^d ≤ price L + volume (d:=d) (fun t => middle d (q L t)) := by
  have a := volume_le (pointCharge h)
  rw [volume_add,volume_add] at a
  have := paid lo (bundle L 0)
  have := paid lo (bundle L 1)
  have := paid lo (bundle L 2)
  have := sumPrice L
  omega

theorem needed (lo : Floor d) (h : exactTwo L) {g : Nat} (gap : price L + g = 2^(d+1)) :
    2^d + g ≤ volume (d:=d) (fun t => middle d (q L t)) := by
  have := complementary lo h
  rw [Nat.pow_succ] at gap;omega

end Ternary.EmberAxis
