import Ternary.HaloScale
import Ternary.IrisDistBall

/-! Concentration in the wide sublist survives adversarial removal of as
many occurrences as the gap. No shape assumptions on the deleted outliers. -/
namespace Ternary.IrisTrim
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip HaloTilt
set_option maxHeartbeats 3500000
variable {d g : Nat} {A M W R N : List (Box (d+3))}

theorem permTotal {α : Type} {L M : List α} (p : L.Perm M) (f : α → Nat) :
    total L f = total M f := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap => simp only [total_cons];omega
  | trans _ _ i j => exact i.trans j

structure Trim (A M W R N : List (Box (d+3))) (g : Nat) : Prop where
  perm : (A++M).Perm (W++R++N)
  small : R.length ≤ g
  narrow : ∀ b ∈ N, 2*pairs (tail b) ≤ d

private theorem join (L K : List (Box (d+3))) :
    massTail (L++K) = massTail L + massTail K := by simp [massTail,total]

theorem charge (lo : Floor (d+2)) (h : Mixed A M)
    (e : A.length+M.length+g=8*2^d) (t : Trim A M W R N g) :
    3*d*W.length+d*(3*g-R.length) ≤ 2*massTail W := by
  have a := t.perm.length_eq
  simp only [List.length_append] at a
  have u := congrArg (fun z => d*z) a
  have f : massTail (A++M) = massTail (W++R++N) := permTotal t.perm _
  rw [join,join,join] at f
  have r : massTail R ≤ (d+d)*R.length := by
    rw [←total_const];apply total_le;intro b _
    exact Nat.add_le_add_left (pairs_le _) _
  have n : 2*massTail N ≤ 3*d*N.length := by
    unfold massTail;rw [←total_scale,←total_const]
    apply total_le;intro b hb;have := t.narrow b hb;omega
  have z := axisBudget lo h
  rw [Nat.pow_add] at z
  have := congrArg (fun m => d*m) e
  have := congrArg (fun m => d*m) (Nat.sub_add_cancel (show R.length ≤ 3*g by have := t.small;omega))
  grind

theorem density (lo : Floor (d+2)) (h : Mixed A M)
    (e : A.length+M.length+g=8*2^d) (t : Trim A M W R N g) (dp : 0<d) :
    2*g ≤ W.length := by
  have u := charge lo h e t
  have r : massTail W ≤ (d+d)*W.length := by
    rw [←total_const];apply total_le;intro b _
    exact Nat.add_le_add_left (pairs_le _) _
  have := Nat.mul_le_mul_left d (show 2*g ≤ 3*g-R.length by have := t.small;omega)
  apply Nat.le_of_mul_le_mul_left _ dp
  grind

theorem moment (lo : Floor (d+2)) (h : Mixed A M)
    (e : A.length+M.length+g=8*2^d) (t : Trim A M W R N g) :
    4*census 1 1 (fun x => stars x*qty W [] x)+d*(3*g-R.length)*2^d ≤ d*2^d*W.length := by
  have p := Nat.mul_le_mul_left (2^d) (charge lo h e t)
  have a := tailMoment W
  simp only [qty,data,marked,total_nil,Nat.add_zero] at a ⊢
  grind

private theorem average (A M : List (Box (d+3)))
    {a b c : Nat} (le : b ≤ a) (pos : 0 < a) (u : c ≤ d)
    (m : census 1 1 (fun x => stars x * qty A M x) ≤ c*(2^d*(A.length+M.length))) :
    HaloTilt.weight a b d c*(2^d*(A.length+M.length)) ≤
      census 1 1 (fun x => qty A M x * HaloTilt.weight a b d (stars x)) := by
  have t (x : Window d) :
      ((a+c*(a-b))*HaloTilt.weight a b d c)*qty A M x ≤
      a*(qty A M x*HaloTilt.weight a b d (stars x)) +
        ((a-b)*HaloTilt.weight a b d c)*(stars x*qty A M x) := by
    have := Nat.mul_le_mul_right (qty A M x) (tangent a b d c _ le pos u (stars_le x))
    grind
  have z := census_mono 1 1 t
  rw [census_mul,quantity,census_add,census_mul,census_mul] at z
  have := Nat.mul_le_mul_left ((a-b)*HaloTilt.weight a b d c) m
  apply Nat.le_of_mul_le_mul_left _ pos
  grind

private theorem geometric (A M : List (Box (d+3)))
    {a b c : Nat} (le : b ≤ a) (pos : 0 < a) (u : c ≤ d)
    (cost : census 1 1 (fun x => stars x * qty A M x) ≤ c*(2^d*(A.length+M.length))) :
    (A.length+M.length)^2*(4^d*(HaloTilt.weight a b d c)^2) ≤
      overlapMass A M*(3*a*a+b*b)^d := by
  have e := average A M le pos u cost
  have q := cauchy (qty A M) (fun x => HaloTilt.weight a b d (stars x)) (by
    rw [squares]
    exact Nat.pow_pos (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) pos) pos) _))
  rw [doubleCount,squares] at q
  have := Nat.le_trans (Nat.mul_le_mul e e) q
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  rw [Nat.pow_two,Nat.pow_two]
  grind


theorem robust (lo : Floor (d+2)) (h : Mixed A M)
    (e : A.length+M.length+g=8*2^d) (t : Trim A M W R N g)
    (k : Nat) (pos : 0 < k) (loss : 8*2^d ≤ (8*k+4)*g) :
    (256*k+1)^(d/(4*k+1))*W.length^2 ≤
      2*(256*k)^(d/(4*k+1))*overlapMass W [] := by
  let j := d/(4*k+1)
  let r := d%(4*k+1)
  have eq : (4*k+1)*j+r=d := Nat.div_add_mod _ _
  have sr : r<4*k+1 := Nat.mod_lt _ (by omega)
  have p : k*j+r ≤ d := by grind
  have m : W.length ≤ (4*k+1)*(3*g-R.length) := by
    have a := t.perm.length_eq
    simp only [List.length_append] at a
    have := t.small
    have := Nat.mul_le_mul_left k t.small
    have := congrArg (fun z => (4*k+1)*z) (Nat.sub_add_cancel (show R.length ≤ 3*g by omega))
    grind
  have v : d*W.length ≤ 4*(k*j+r)*W.length + d*(3*g-R.length) := by
    have := Nat.mul_le_mul_left j m
    have := congrArg (fun u => u*W.length) eq
    have := congrArg (fun u => u*(3*g-R.length)) eq
    grind
  have c : census 1 1 (fun x => stars x * qty W [] x) ≤ (k*j+r)*(2^d*(W.length+([] : List (Box (d+3))).length)) := by
    have := moment lo h e t
    have := Nat.mul_le_mul_right (2^d) v
    simp only [List.length_nil,Nat.add_zero];grind
  have f := geometric W [] (a:=64*k+1) (b:=64*k) (by omega) (by omega) p c
  simp only [List.length_nil,Nat.add_zero] at f
  have a := scale k j r pos (by omega)
  rw [eq] at a
  have mult := Nat.mul_le_mul_left ((W.length)^2) a
  have u := Nat.mul_le_mul_left (2*(256*k)^j) f
  have pp : 0 < base k := by unfold base;grind
  change (256*k+1)^j*(W.length)^2 ≤ 2*(256*k)^j*overlapMass W []
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (base k)^d from Nat.pow_pos pp)
  unfold base at mult ⊢
  grind


end Ternary.IrisTrim
