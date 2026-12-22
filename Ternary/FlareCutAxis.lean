import Ternary.FlareCutLedger

/-! Projected singleton graph constraints. A projection can have
multiplicity six; none of the even-list estimates require clipping. -/
namespace Ternary.FlareCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open DawnMix EmberPattern EmberLedger
open scoped Classical
set_option maxHeartbeats 2000000
variable {d : Nat} {L A B : List (Box d)}

open EmberAxis
variable {C : Bag (d+1)}

def right (C : Bag (d+1)) (t : Point d) := tally (R C).m t + q C t
def w (f : Point d → Nat) := census 1 1 fun x => Lower.mass x f % 2

theorem fullMass (h : exactTwo C) (t : Point d) :
    tally (R C).s t + 2*right C t = 6 := by
  have a := activity h t
  unfold EmberAxis.mass at a
  unfold right;omega

theorem singletonEven (h : exactTwo C) : Balanced (R C).s := by
  intro t;have := fullMass h t;omega

theorem pointWindow (h : exactTwo C) (x : Window d) :
    total (R C).s (vol x) % 4 = (2+2*Lower.mass x (right C)) % 4 := by
  have a (t) : (tally (R C).s t) % 4 = (2 + 2*right C t)%4 := by
    have := fullMass h t; omega
  have z := congruent x a
  rw [mass_tally,mass_add,mass_mul] at z
  have := mass_two x;omega

theorem complement (h : exactTwo C) :
    CometCore.weight (R C).s + w (right C) = 2^d*2^d := by
  have y (x : Window d) : bit (R C).s x + Lower.mass x (right C) % 2 = 1 := by
    have := pointWindow h x
    unfold bit;omega
  rw [CometCore.weight,w,←census_add,funext y,census_const,Nat.one_mul,←Nat.mul_pow]

theorem projected (h : exactTwo C) :
    3*(2^d*2^d) ≤ 2^d*((R C).s.length + CometInd.edges (R C).s) + 3*w (right C) := by
  have := densityEven (singletonEven h)
  have := complement h;omega

theorem estimate {H : List (Box d)} (f : Point d → Nat) (a : ∀ x : Window d,
    Lower.mass x f % 2 = count H x % 2) : w f ≤ 2^d * H.length := by
  rw [w,←census_count];apply census_mono
  intro x;rw [a];omega

theorem simple (h : exactTwo C) {H : List (Box d)}
    (a : CometPlane.Rep (EmberAxis.profile C) H) :
    3*2^d ≤ (R C).s.length + CometInd.edges (R C).s + 3*((R C).m.length + H.length) := by
  have k : w (right C) ≤ 2^d * ((R C).m.length+H.length) := by
    have v := estimate (H:=(R C).m++H) (right C) (by
      intro x
      unfold right
      rw [mass_add,mass_tally]
      have e := a x
      unfold EmberAxis.profile at e
      have b : count (R C).m x % 2 = total (R C).m (vol x) % 2 := totalMod _ _
      have g : count ((R C).m++H) x = count (R C).m x + count H x := by simp [count,total]
      rw [g];omega)
    rw [List.length_append] at v;exact v
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm (2^d) 3,Nat.mul_add,Nat.mul_left_comm (2^d) 3]
  have := projected h;omega

theorem demand (lo : Floor d) (h : exactTwo C) {g : Nat}
    (loss : price C + g = 2^(d+1)) :
    6*g+3*extra C + 2*(R C).s.length ≤ CometInd.edges (R C).s + C.s.length := by
  have a := EmberAxis.identity lo h
  have b : CometPlane.Cert (EmberAxis.profile C)
      ((3*2^d - ((R C).s.length + CometInd.edges (R C).s + 3*(R C).m.length) + 2)/3) := by
    intro H u;have := simple h u;omega
  have := triplePrice h b
  rw [Nat.pow_succ] at loss;unfold EmberAxis.price at a loss;omega

theorem quiet (lo : Floor d) (h : exactTwo C) {g : Nat}
    (loss : price C + g = 2^(d+1)) (silence : ∀ t, q C t % 2 = 0) :
    6*g+3*extra C + 2*(R C).s.length ≤ CometInd.edges (R C).s := by
  have a := EmberAxis.identity lo h
  have b : CometPlane.Rep (EmberAxis.profile C) [] := fun x => vanishes x silence
  have := simple h b
  rw [List.length_nil] at this
  rw [Nat.pow_succ] at loss;unfold EmberAxis.price at a loss;omega

/-- Arbitrary occurrence cut via equality of multiplicities. -/
theorem cut (h : exactTwo C)
    (s : ∀ t, tally A t + tally B t = tally (R C).s t) :
    2^d*2^d ≤ 2^d*(CometInd.edges A + CometInd.edges B) +
        w (fun t => right C t + tally B t) := by
  have e : Matches A B := by intro t;have := s t;have := singletonEven h t;omega
  have z (x : Window d) : 1 ≤ (duos A (lit x) + duos B (lit x)) +
      Lower.mass x (fun t => right C t + tally B t) % 2 := by
    have a := pointWindow h x
    have b := congrArg (Lower.mass x) (funext s)
    rw [mass_add,mass_tally,mass_tally,mass_tally] at b
    have := signedRule e x
    rw [mass_add,mass_tally];omega
  have a := census_mono 1 1 z
  rw [census_const,Nat.one_mul,census_add,census_add,liveCount,liveCount] at a
  rw [←Nat.mul_pow,Nat.mul_add];exact a

end Ternary.FlareCut
