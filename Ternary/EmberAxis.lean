import Ternary.EmberAxisTrade
import Ternary.CometPlaneExact

/-! Parity sees precisely the classes q=1 and q=3. Each colour
separately has to realize that same parity vector, using only
ordinary (non-mask) occurrences. -/
namespace Ternary.EmberAxis
open Lower Chart DawnMix CometPlane Active SupportCode
set_option maxHeartbeats 1500000
variable {d : Nat}

def key (i : Fin 3) : Side → Nat
  | .one j | .omitOne j => if i = j then 1 else 0
def unitAt (i : Fin 3) : Side → Nat
  | .one j => if i = j then 1 else 0
  | _ => 0
def pairAt (i : Fin 3) : Side → Nat
  | .omitOne j => if i = j then 1 else 0
  | _ => 0

def hue (L : Bag (d+1)) (i : Fin 3) := scan L (key i)
def byUnit (L : Bag (d+1)) (i : Fin 3) := scan L (unitAt i)
def byPair (L : Bag (d+1)) (i : Fin 3) := scan L (pairAt i)

private theorem keyRule (i : Fin 3) (a : Side) :
    key i a + a.hit i = pair a + 2*unitAt i a ∧
    a.hit i + pairAt i a = pair a + unitAt i a ∧
    key 0 a + key 1 a + key 2 a = 1 ∧ pair a + single a = 1 := by
  cases a with
  | one j | omitOne j => revert i j;decide

private theorem hueRule (A : List (Box (d+1))) (i : Fin 3) (x : Point d) :
    tally (select (key i) A) x + tally (select (·.hit i) A) x =
      tally (select pair A) x + 2*tally (select (unitAt i) A) x := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have e (f) : tally (select f (b::A)) x =
        f b.1 * hit b.2 x + tally (select f A) x := by
      rw [show select f (b::A) = List.replicate (f b.1) b.2 ++ select f A by simp [select],
        Cycle.count_join]
      simp [tally]
    have := congrArg (· * hit b.2 x) (keyRule i b.1).1
    rw [e,e,e,e];grind

private theorem lengths (A : List (Box (d+1))) (i : Fin 3) :
    (select (·.hit i) A).length + (select (pairAt i) A).length =
      (select pair A).length + (select (unitAt i) A).length ∧
    (select (key 0) A).length + (select (key 1) A).length +
      (select (key 2) A).length = A.length ∧
    (select pair A).length + (select single A).length = A.length := by
  induction A with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b A ih =>
    have e (f) : (select f (b::A)).length = f b.1 + (select f A).length := by simp [select]
    have := keyRule i b.1
    simp only [e,List.length_cons]
    omega

variable {L : Bag (d+1)}

theorem gapColour (lo : Floor d) (h : exactTwo L) {g : Nat}
    (gap : price L+g=2^(d+1)) (i : Fin 3) :
    price (byPair L i) + slack L i = price (byUnit L i) + g + extra L := by
  have s : slack L i + 2^d = price (strip L i) :=
    Nat.sub_add_cancel (floorPrice lo (sliceExact h i))
  have a := identity lo h
  have b := lengths L.s i
  have c := lengths L.m i
  rw [Nat.pow_succ] at gap
  simp only [price,strip,byPair,byUnit,R,scan] at *
  omega

theorem excessEach (lo : Floor d) (h : exactTwo L) {g : Nat}
    (gap : price L+g=2^(d+1)) (i : Fin 3) :
    price (byUnit L i) + g ≤ price (byPair L i) := by
  have a := gapColour lo h gap i
  have k : slack L i ≤ extra L := by
    unfold extra;rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega
  omega

theorem hueMass (h : exactTwo L) (i : Fin 3) (x : Point d) :
    mass (hue L i) x + 2 = q L x + 2*mass (byUnit L i) x := by
  have a := hueRule L.s i x
  have b := hueRule L.m i x
  have c := sliceExact h i x
  simp only [mass,hue,strip,byUnit,q,P,scan] at *
  omega

def profile (L : Bag (d+1)) : Window d → Nat := fun z => Lower.mass z (q L)

private theorem parity (z : Window d) (A : Bag d) :
    Lower.mass z (mass A) % 2 = count A.s z % 2 := by
  have f : (mass A) = fun x => tally A.s x + 2*tally A.m x := rfl
  rw [f,mass_add,mass_mul,mass_tally]
  have a : count A.s z % 2 = total A.s (vol z) % 2 := by
    generalize A.s = B
    induction B with
    | nil => rfl
    | cons b B ih =>
      unfold count at *
      rw [total_cons,total_cons]
      unfold oddHit at *
      omega
  omega

theorem hueRep (h : exactTwo L) (i : Fin 3) :
    Rep (profile L) (hue L i).s := by
  intro z
  have a := congrArg (Lower.mass z) (funext (hueMass h i))
  rw [mass_add,mass_add,mass_mul] at a
  rw [profile,←parity]
  have := mass_two z
  omega

theorem triplePrice (h : exactTwo L) {k : Nat} (c : Cert (profile L) k) :
    3*k ≤ L.s.length := by
  have a (i : Fin 3) := c _ (hueRep h i)
  have := a 0;have := a 1;have := a 2
  have := (lengths L.s 0).2.1
  simp only [hue,scan] at *
  omega

theorem joint (lo : Floor d) (h : exactTwo L)
    {k g : Nat} (cert : Search k (profile L)) (gap : price L + g = 2^(d+1)) :
    3*k + L.m.length + g ≤ 2^(d+1) ∧
    2*g + extra L ≤ volume (active L) + volume (low L) * (2*(d-1)) ∧
    (∀ i, price (byUnit L i) + g ≤ price (byPair L i)) := by
  have := triplePrice h ((complete _ _).mp cert)
  refine ⟨?_,necessary lo h gap,excessEach lo h gap⟩
  unfold price at gap;omega

end Ternary.EmberAxis
