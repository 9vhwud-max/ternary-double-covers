import Ternary.EmberAxisFill

/-! Necessary point and cut costs in a first mixed counterexample. -/
namespace Ternary.EmberAxis
open DawnMix Cycle
set_option maxHeartbeats 1300000
variable {d : Nat} {L : Bag (d+1)}

def active (L : Bag (d+1)) (y : Point d) := q L y - 2
def low (L : Bag (d+1)) (y : Point d) := 2 - q L y

/-- Each omission multiplicity lies between zero and three. The high
region needs one extra mask, while the low region needs clipping. -/
theorem supply (h : exactTwo L) (y : Point d) :
    q L y ≤ 3 ∧ mass (R L) y + 2*active L y = 2 + 2*low L y := by
  have := activity h y
  unfold active low
  omega

theorem corrected (lo : Floor d) (h : exactTwo L) {E : List (Box d)}
    (e : ∀ y, tally E y = active L y) :
    2*(2^(d+1)) + extra L ≤ 2*price L + E.length + volume (low L) * (2*(d-1)) := by
  have s := repair lo (R L) E (low L) (fun y => by rw [e];exact (supply h y).2)
  have := identity lo h
  rw [Nat.pow_succ];omega

theorem necessary (lo : Floor d) (h : exactTwo L) {g : Nat}
    (gap : price L + g = 2^(d+1)) :
    2*g + extra L ≤ volume (active L) + volume (low L) * (2*(d-1)) := by
  obtain ⟨E,k,e⟩ := masksFor (active L)
  have := corrected lo h e
  omega

theorem highOnly (lo : Floor d) (h : exactTwo L) {E : List (Box d)}
    (e : ∀ y, tally E y = active L y) (high : ∀ y, 2 ≤ q L y) :
    2*(2^(d+1)) + extra L ≤ 2*price L + E.length := by
  have g : exactTwo ⟨(R L).s,(R L).m++E⟩ := by
    intro y
    have u := (supply h y).2
    have w := high y
    rw [show low L y = 0 by unfold low;omega] at u
    simp only [mass,count_join,e] at *
    omega
  have := floorPrice lo g
  have := identity lo h
  rw [Nat.pow_succ]
  simp only [price,List.length_append] at *
  omega

/-- Arbitrary repair, allowing a shared removal over many low points.
A and B measure the price recovered and spent before filling holes. -/
theorem trade (lo : Floor d) (h : exactTwo L)
    {E : List (Box d)} (e : ∀ y, tally E y = active L y)
    {Q : Bag d} (trimmed : ∀ y, mass Q y + 2*low L y = mass (R L) y)
    {A B : Nat} (cost : price Q + A ≤ price (R L) + B) :
    2*(2^(d+1)) + extra L + A ≤ 2*price L + E.length + B := by
  have g : exactTwo ⟨Q.s,Q.m++E⟩ := by
    intro y
    have u := (supply h y).2
    have w := trimmed y
    simp only [mass,count_join,e] at *
    omega
  have := floorPrice lo g
  have := identity lo h
  rw [Nat.pow_succ]
  simp only [price,List.length_append] at *
  omega

theorem exchange (lo : Floor d) (h : exactTwo L) {E : List (Box d)}
    (e : ∀ y, tally E y = active L y) {Q D : Bag d}
    (decomp : ∀ y, mass Q y + mass D y = mass (R L) y)
    (save : price Q + price D ≤ price (R L))
    (discount : ∀ y, mass D y = 2*low L y) :
    2*(2^(d+1)) + extra L + price D ≤ 2*price L + E.length := by
  exact trade lo h e (Q:=Q) (fun y => by rw [←discount];exact decomp y) (B:=0) save

theorem noAxis (lo : Floor d) (h : exactTwo L) (loss : price L < 2^(d+1))
    {E : List (Box d)} (e : ∀ y, tally E y = active L y)
    (small : E.length ≤ 1 + extra L) :
    ∃ y, q L y ≤ 1 := by
  apply Classical.byContradiction;intro p
  have y := highOnly lo h e (fun t => by
    have a : ¬ q L t ≤ 1 := fun b => p ⟨t,b⟩
    omega)
  omega

end Ternary.EmberAxis
