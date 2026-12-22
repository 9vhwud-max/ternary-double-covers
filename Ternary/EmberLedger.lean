import Ternary.EmberPattern
import Ternary.CometCoreWeight

/-! Point-by-point choices of residual certificate, including signed
corrections of a partial double cover. Prices are in sixths of a box. -/
namespace Ternary.EmberLedger
open Lower Chart SupportCode DawnMix EmberPattern CometCore
set_option maxHeartbeats 1800000
variable {d : Nat} {L : List (Box d)} {f g u : Point d → Nat} {a b : Nat}

def charge (f : Point d → Nat) (x : Window d) := fuel (mass x f)
def Pays (f : Point d → Nat) (a : Nat) :=
  6*census 1 1 (charge f) ≤ 2^d*a

theorem combine (r : Pays f a) (s : Pays g b)
    (e : (∀ t, u t = f t + g t) ∨ (∀ t, u t + g t = f t)) :
    Pays u (a+b) := by
  have z (x : Window d) : charge u x ≤ charge f x + charge g x := by
    unfold charge
    rcases e with e|e
    · rw [funext e,mass_add];exact fuelAdd _ _
    have h : mass x u + mass x g = mass x f := by rw [←mass_add,funext e]
    unfold fuel;split <;> split <;> split <;> omega
  have w := census_mono 1 1 z
  rw [census_add] at w
  unfold Pays at *
  rw [Nat.mul_add];omega

theorem boxes (L : List (Box d)) :
    Pays (tally L) (3 * total L (fun b => 2+pairs b)) := by
  induction L with
  | nil =>
    have a : charge (tally ([] : List (Box d))) = fun _ => 0 := by
      funext x;rw [charge,mass_tally];rfl
    simp [Pays,a,census_const]
  | cons b L ih =>
    have r : Pays (hit b) (3*(2+pairs b)) := by
      have a : charge (hit b) = fun x => fuel (vol x b) := by
        funext x;rw [charge,mass_hit]
      rw [Pays,a]
      have := fuelOne b
      grind
    rw [total_cons,Nat.mul_add]
    exact combine r ih (Or.inl (fun _ => rfl))

theorem masks (L : List (Box d)) :
    Pays (fun t => 2*tally L t) (6*L.length) := by
  induction L with
  | nil =>
    have a : charge (fun t => 2*tally ([] : List (Box d)) t) = fun _ => 0 := by
      funext x;rw [charge,mass_mul,mass_tally];rfl
    simp [Pays,a,census_const]
  | cons b L ih =>
    have r : Pays (fun t => 2*hit b t) 6 := by
      have a : charge (fun t => 2*hit b t) = fun x => fuel (2*vol x b) := by
        funext x;rw [charge,mass_mul,mass_hit]
      rw [Pays,a,fuelTwo,Nat.mul_comm];exact Nat.le_refl _
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    apply combine r ih
    left;intro t
    change 2*(hit b t+tally L t) = _
    rw [Nat.mul_add]

theorem graph (h : Twice L) :
    Pays (tally L) (2*(L.length + CometInd.edges L)) := by
  have a : charge (tally L) = bit L := by
    funext x;rw [charge,mass_tally,bit]
    have := CometCore.even h x
    unfold fuel;split <;> omega
  have y := density h
  rw [Pays,a,Nat.mul_left_comm (2^d)]
  unfold CometCore.weight at y;omega

/-- The extra list H may partition the singly covered region of L.
Only the price of its traces is charged; signs are taken before reducing. -/
theorem signed (L H : List (Box d)) (h : Twice (L++H)) :
    Pays (tally L) (2*((L++H).length + CometInd.edges (L++H))
      + 3 * total H (fun b => 2+pairs b)) := by
  exact combine (graph h) (boxes H) (Or.inr fun t => (Cycle.count_join L H t).symm)

end Ternary.EmberLedger
