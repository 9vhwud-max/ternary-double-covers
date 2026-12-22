import Ternary.EmberLiftDrift
import Ternary.DawnDimSmall

/-! A global mixed shortfall is visible in *every* puncture. -/
namespace Ternary.EmberLift
open DawnMix Lower CometCore SupportCode Active Active.Refine CometInd
open Chart Beacon
open scoped Classical
set_option maxHeartbeats 1500000
variable {d : Nat} {S M : List (Box d)}

theorem twice (h : Mixed S M) : Twice S := by
  intro t;have := h t;omega

theorem visible (h : Mixed S M) :
    2^d*2^d ≤ CometCore.bill S + 2^d*M.length := by
  have a : (fun _ : Point d => 2) = fun t => 2*(inner S t + tally M t) := by
    funext t; have := h t;unfold inner;omega
  have z (x : Window d) : 1 ≤ CometCore.load S x + count M x := by
    have f := mass_two x
    rw [a,mass_mul,mass_add,mass_tally] at f
    have y : count M x % 2 = total M (vol x) % 2 := totalMod _ _
    unfold CometCore.load;omega
  have v := census_mono 1 1 z
  rw [census_const,Nat.one_mul,census_add,census_count] at v
  rw [←Nat.mul_pow];exact v

theorem puncture {A : List (Box d)} {b : Box d} {k : Nat}
    (h : Mixed S M) (e : S.length + M.length + k ≤ 2^d)
    (p : S.Perm (b::A)) : Rooted A [b] ∧ (A.length+k)*2^d ≤ CometCore.bill A := by
  have t (y) : hit b y + tally A y + 2*tally M y = 2 := by
    have u := h y
    have a {E F : List (Box d)} (q : E.Perm F) : tally E y = tally F y := by
      induction q with
      | nil => rfl
      | cons => simp [tally] at *;omega
      | swap => simp [tally];omega
      | trans _ _ i j => exact i.trans j
    rw [a p] at u
    exact u
  have f : Rooted A [b] := by
    refine ⟨by simp, fun y => by have := t y;omega, fun y => ?_⟩
    rw [show tally [b] y = hit b y by simp [tally]]
    have := t y;have := hitBit b y;omega
  have a : (fun _ : Point d => 2) = fun y => 2*(inner A y + tally M y + hit b y) := by
    funext y;have := t y;have := hitBit b y;unfold inner;omega
  have z (x : Window d) : 1 ≤ CometCore.load A x + count M x + oddHit x b := by
    have g := mass_two x
    rw [a,mass_mul,mass_add,mass_add,mass_tally,mass_hit] at g
    have y : count M x % 2 = total M (vol x) % 2 := totalMod _ _
    unfold CometCore.load oddHit;omega
  have v := census_mono 1 1 z
  rw [census_const,Nat.one_mul,census_add,census_add,census_count,odd_count,
    show 1+3*1=2*2 by decide,Nat.mul_pow] at v
  have w := Nat.mul_le_mul_right (2^d) e
  rw [p.length_eq,List.length_cons,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul,
    Nat.mul_comm M.length] at w
  refine ⟨f,?_⟩
  rw [Nat.add_mul,CometCore.bill];omega

theorem edgeDemand {k : Nat} (h : Mixed S M) (e : S.length + M.length + k ≤ 2^d) :
    2*S.length+3*k ≤ CometInd.edges S := by
  have y : CometCore.bill S = CometCore.weight S := by
    have a : tally S = fun t => 2*inner S t := by
      funext t;have := twice h t;unfold inner;omega
    apply congrArg (census 1 1)
    funext x;rw [CometCore.load,bit,←mass_tally,a,mass_mul];omega
  have w := visible h
  rw [y] at w
  have f := density (twice h)
  have g := Nat.mul_le_mul_left (2^d) e
  rw [Nat.mul_add,Nat.mul_add] at g
  rw [Nat.mul_add] at f
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 2,Nat.mul_left_comm (2^d) 3]
  omega

private theorem pairsCap (L : List (Box d)) :
    2*CometInd.edges L + L.length ≤ L.length*L.length := by
  unfold CometInd.edges
  induction L with
  | nil => simp [duos]
  | cons b L ih =>
    have u := total_le L (adj b) (fun _ => 1) (fun c _ => by unfold adj; split <;> omega)
    rw [total_const,Nat.one_mul] at u
    rw [duos,List.length_cons]
    grind

theorem sizeSix (h : Mixed S M) (e : S.length + M.length < 2^d) :
    6 ≤ S.length := by
  have := pairsCap S
  have := edgeDemand (k:=1) h (by omega)
  apply Classical.byContradiction;intro no
  have f := Nat.mul_le_mul_left S.length (show S.length ≤ 5 by omega)
  omega

end Ternary.EmberLift
