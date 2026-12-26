import Ternary.PloverFog

/-! The comparison for one pair of side labels. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

/-- Remove one coordinate without assuming the other intersections are nonempty. -/
theorem factor (v : Window d) (b : Box d) (i : Fin d) :
    ∃ t, vol v b = overlap (axis v i) (axis b i)*t ∧
      ∀ y, vol (put v i y) b = overlap y (axis b i)*t := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨vol v.2 b.2,rfl,fun _ => rfl⟩
    | succ j =>
      obtain ⟨t,h,g⟩ := ih v.2 b.2 j
      refine ⟨overlap v.1 b.1*t,?_,?_⟩
      · change overlap v.1 b.1*vol v.2 b.2 = overlap (axis v.2 j) (axis b.2 j)*_
        rw [h,Nat.mul_left_comm]
      · intro y
        change overlap v.1 b.1*vol (put v.2 j y) b.2 = overlap y (axis b.2 j)*_
        rw [g,Nat.mul_left_comm]

private def pin (t : Nat) (s : Side) (x : Cut) := if overlap x s*t = 1 then 1 else 0

private theorem tags (x : Cut) (s u : Side) (t : Nat)
    (hs : isPair s = 1) (hu : isPair u = 1) (hx : overlap x s = 1) :
    x ≠ none ∧
    ((diff s u=0 ∧ pin t u (switch s x)=pin t u x ∧
        sum3 (fun z => pin t u (some z))=2*pin t u x) ∨
     (diff s u=1 ∧ sum3 (fun z => pin t u (some z))=2*pin t u x + 2*pin t u (switch s x))) := by
  cases s with
  | one _ => contradiction
  | omitOne i =>
    cases u with
    | one _ => contradiction
    | omitOne j =>
      clear hs hu
      have hz : ∀ i : Fin 3, overlap none (.omitOne i) ≠ 1 := by decide
      cases x with
      | none => exact (hz i hx).elim
      | some v =>
        by_cases g : t=1
        · subst t; revert i j v; decide
        · have no (n : Nat) : n*t ≠ 1 := by
            cases n with
            | zero => simp
            | succ n =>
              by_cases ht : t=0
              · simp [ht]
              rw [Nat.succ_mul]; omega
          have hd : diff (.omitOne i) (.omitOne j) = 0 ∨ diff (.omitOne i) (.omitOne j) = 1 := by
            unfold diff; split <;> simp
          simpa [pin,no,sum3] using hd

def price (a : Nat) (b e : Box d) (i : Fin d) :=
  if diff (axis b i) (axis e i)=0 then fixedMass a else cubeMass a

def Link (a : Nat) (b e : Box d) (i : Fin d) (f : Weight d) :=
  ∀ v, overlap (axis v i) (axis b i) = 1 →
    cubeMass a * mist a i f v = price a b e i * pulse a b i f v

theorem letter_link {a : Nat} (ha : 1 ≤ a) {i : Fin d}
    (hb : isPair (axis b i) = 1) (he : isPair (axis e i) = 1) :
    Link a b e i (mark e) := by
  intro v hv
  obtain ⟨t,h,g⟩ := factor v e i
  obtain ⟨hn,hp⟩ := tags _ _ _ t hb he hv
  have hm : mark e v = pin t (axis e i) (axis v i) := by unfold mark pin; rw [h]
  have hw (y : Cut) : mark e (put v i y) = pin t (axis e i) y := by unfold mark pin; rw [g]
  simp only [mist,turn,hn,ite_false,hm,hw,pulse,Chart.flip,price]
  have ht := reweight ha
  unfold fogMass at ht
  rcases hp with ⟨h0,h1,hs⟩|⟨h1,hs⟩
  · simp only [h0,ite_true,h1,hs]
    unfold cubeMass fixedMass
    grind
  · simp only [h1,show ¬(1:Nat)=0 by decide,ite_false,hs]
    unfold cubeMass fixedMass
    grind

end Ternary.Plover
