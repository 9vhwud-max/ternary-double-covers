import Ternary.DawnCycle

namespace Ternary.Dawn
open Lower Cycle CometCore SupportCode
set_option maxHeartbeats 2000000

def pole (b : Bool) : (n : Nat) → Box n
  | 0 => ()
  | n+1 => (stay b,pole b n)

theorem solidPole (b : Bool) (n : Nat) :
    solid (stay b) n = [pole b n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [solid,ih];rfl

def root (n : Nat) : Box (n+1) := (.omitOne 2,pole true n)
def openCycle (n : Nat) : List (Box (n+1)) :=
  front (stay false) (single true false n) ++ single true true (n+1)

variable {d : Nat}

theorem origin (n : Nat) :
    (root n :: openCycle n).Perm (wide (n+1)) := by
  unfold wide openCycle
  rw [single,single,Bool.not_false,solidPole _ n,solidPole _ n]
  exact (List.perm_append_comm (l₁:=[root n])
    (l₂:=front (stay false) (single true false n))).append_right _

theorem lenOpen (n : Nat) : (openCycle n).length = 2*n+1 := by
  simp [openCycle];omega

theorem balance (n : Nat) (t : Point (n+1)) :
    hit (root n) t + tally (openCycle n) t = tally (wide (n+1)) t := by
  have f {A B : List (Box (n+1))} (p : A.Perm B) : tally A t = tally B t := by
    induction p with
    | nil => rfl
    | cons b h ih => simp only [tally,List.map_cons,List.sum_cons] at ih ⊢;rw [ih]
    | swap => simp only [tally,List.map_cons,List.sum_cons];omega
    | trans _ _ i j => exact i.trans j
  exact f (origin n)

theorem twiceWide (d : Nat) : Twice (wide d) := by
  intro t;have := certificate t;omega

theorem rootedOpen (n : Nat) : Rooted (openCycle n) [root n] := by
  refine ⟨by simp,?_,?_⟩ <;> intro t <;>
    have a := balance n t <;> have b := twiceWide _ t <;> have c := hitBit (root n) t
  · omega
  · simp [tally] at *;omega

theorem partitionOpen (n : Nat) (t : Point (n+1)) :
    inner (wide (n+1)) t = inner (openCycle n) t + hit (root n) t := by
  have := balance n t
  have := twiceWide _ t
  have := hitBit (root n) t
  unfold inner;omega

theorem wideLoad (x : Window d) : load (wide d) x = on (reg x) := by
  have a : tally (wide d) = fun t => 2*inner (wide d) t := by
    funext t;have := twiceWide d t;unfold inner;omega
  rw [←bitEq,bit,←mass_tally,a,mass_mul,load]
  omega

private theorem marked : ∀ z ∈ states, ∀ s : Cut,
    (overlap s (.omitOne 2) * z.v) % 2 ≤ on (advance s z) := by
  intro z h s
  cases s with
  | none => revert z;decide +kernel
  | some i => revert z i;decide +kernel

theorem rootSubset (n : Nat) (x : Window (n+1)) :
    oddHit x (root n) ≤ load (wide (n+1)) x := by
  obtain ⟨s,y⟩ := x
  have p := marked (reg y) (reachable y) s
  have a : (reg y).v = vol y (pole true n) % 4 := by
    simp [reg,solidPole,total]
  rw [a,Nat.mul_mod,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),←Nat.mul_mod] at p
  rw [wideLoad (d:=n+1) (s,y),step s y]
  exact p

theorem disjoint (n : Nat) (x : Window (n+1)) :
    load (openCycle n) x + oddHit x (root n) = load (wide (n+1)) x := by
  have a := rootSubset n x
  unfold load oddHit at *
  rw [funext (partitionOpen n),mass_add,mass_hit] at a ⊢
  omega

theorem billWide (d : Nat) : bill (wide d) + 2*d = 2*d*2^d := by
  rw [bill,funext (wideLoad (d:=d))]
  exact (counts d).2.2.2

theorem billOpen (n : Nat) :
    bill (openCycle n) + 2*(n+1) = (openCycle n).length * 2^(n+1) := by
  have a := billWide (n+1)
  rw [bill,←funext (disjoint n),census_add,odd_count] at a
  rw [bill,lenOpen]
  grind

theorem smallGap (n : Nat) (h : 2 ≤ n) : 2*(n+1) < 2^(n+1) := by
  induction h with
  | refl => decide
  | @step i hi ih => rw [Nat.pow_succ _ (i+1)];omega

theorem violation (n : Nat) (h : 2 ≤ n) :
    ¬Safe (openCycle n) ∧ ¬Safe (wide (n+1)) := by
  have a := smallGap n h
  have b := billOpen n
  have c := billWide (n+1)
  unfold Safe
  rw [len_wide,Nat.mul_comm (2^(n+1)),Nat.mul_comm (2^(n+1))]
  omega

end Ternary.Dawn
