import Ternary.StiltMass

/-! Counting the supports at a given vertex. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Sora Myrtle
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {f : Plan d}

def fan (F : Array3 d) (i : Fin d) := sumI (fun j => sumI (F i j))

theorem vertex_mass (L : List (Box d)) (w : Nat → Nat) (w0 : w 0=0) (i : Fin d) :
    fan (table L w) i ≤ 2 * blocks L w := by
  let F : Array3 d := fun a b c => if a=i then table L w i b c else 0
  have e : sumT F = fan (table L w) i := by
    have y (a) : fan F a = if a=i then fan (table L w) i else 0 := by
      by_cases h : a=i <;> simp [fan,F,h,sumI_zero]
    change sumI (fan F) = _
    simp only [funext y,single]
  have h (a b c : Fin d) : Six F a b c ≤ 2*table L w a b c := by
    have g := six_cells L w a b c
    have r : ¬Distinct a b c → table L w a b c=0 :=
      fun t => (congrArg w (show size3 L a b c=0 from ite_eq_right t)).trans w0
    unfold Six F
    unfold Distinct at r
    grind
  have t := monoT h
  rw [six_total,e,mulT,flat L w w0] at t; omega

theorem vertex_even (L : List (Box d)) (w : Nat → Nat) (w0 : w 0=0) (i : Fin d) :
    fan (table L w) i % 2 = 0 := by
  let G (a b : Fin d) := if a<b then table L w i a b else 0
  have y (a b : Fin d) : table L w i a b = G a b + G b a := by
    have h : table L w i b a = table L w i a b :=
      congrArg w (size23 L i b a)
    have z : a=b → table L w i a b=0 := fun e =>
      (congrArg w (show size3 L i a b=0 from ite_eq_right (fun t => t.2.2 e))).trans w0
    unfold G; grind
  have t : table L w i = fun a b => G a b + G b a := by funext a b; exact y a b
  unfold fan
  rw [t]
  simp only [sumI_add]
  have := transpose G
  omega

theorem ward (H : Base L) (z : ∀ j, Xi L j=0 ∨ Xi L j=9) (f : Plan d) (i j : Fin d) :
    sumI (bids L f i j) = 0 ∨ sumI (bids L f i j) = 3 := by
  by_cases h : Xi L i=0
  · have e := H.bill f h j
    have := z j; split at e <;> omega
  exact .inl (by rw [show bids L f i j = fun _ => 0 from funext (dead f h j),sumI_zero])

theorem ward_all (H : Base L) (z : ∀ j, Xi L j=0 ∨ Xi L j=9) (f : Plan d) (i : Fin d) :
    fan (liftCost L f) i % 3 = 0 := by
  let M j := sumI (bids L f i j)
  have h : M = fun j => 3 * (M j / 3) := by
    funext j; have := ward H z f i j; unfold M; omega
  have e : sumI M = 3 * sumI (fun j => M j / 3) := by
    conv => lhs; rw [h]
    rw [sumI_mul]
  unfold fan liftCost
  simp only [sumI_add]
  have := transpose (bids L f i)
  unfold M at e; omega

end Ternary.Stilt
