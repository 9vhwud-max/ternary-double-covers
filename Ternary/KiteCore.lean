import Ternary.KiteLocal
import Ternary.KiteCorePrice

/-! Quantitative ordinary rigidity, without a common axis premise. -/
namespace Ternary.KiteCore
open Lower Chart DawnMix CometCore HaloAxis
open scoped Classical
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))} {i : Fin (d+1)}

private theorem flat (n a : Nat) : sumI (fun _ : Fin n => a) = n*a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI,ih,Nat.succ_mul,Nat.add_comm]

theorem normal (h : Mixed A M) (bad : A.length+M.length<2^(d+1))
    (small : A.length<d+3) : ∃ i, ¬Changes A i := by
  have s := EmberLift.sizeSix h bad
  have t := bound (EmberLift.twice h) (by omega)
  apply Classical.byContradiction;intro no
  have a (i : Fin (d+1)) : active A i=1 := by
    have r : Changes A i := Classical.byContradiction fun n => no ⟨_,n⟩
    simp [active,r]
  unfold extent at t
  rw [funext a,flat,Nat.mul_one] at t;omega

theorem room (_h : Mixed A M) (i : Fin (d+1)) (lo : KiteCore.Local A M)
    (bad : A.length+M.length<2^(d+1)) :
    total A (flag i) + total M (flag i) + 2 ≤ 2^d := by
  have := lo i
  rw [Nat.pow_succ] at bad;omega

theorem countCap (A : List (Box (d+1))) (i : Fin (d+1)) :
    sum3 (amount A i) ≤ A.length := by
  have y := total_le A (flag i) (fun _ => 1) (fun b _ => by
    have := Flare.sizes (axis b i);unfold flag;omega)
  rw [total_const,Nat.one_mul] at y
  rw [show sum3 (amount A i) = total A (flag i) from classLength _ _]
  exact y

theorem largeLetter (h : Mixed A M) (quiet : ¬Changes A i) (lo : KiteCore.Local A M)
    (bad : A.length+M.length<2^(d+1)) :
    12 ≤ sum3 (amount A i) ∨ ∃ v, 7 ≤ amount A i v := by
  have := concentration h quiet (room h i lo bad)
  apply Classical.byContradiction;intro no
  have b (v) := Nat.mul_le_mul_left (amount A i v) (show amount A i v ≤ 6 by
    exact Nat.le_of_not_gt fun u => no (Or.inr ⟨v,u⟩))
  have := b 0;have := b 1;have := b 2
  apply no; left
  simp only [sum3] at *
  omega

theorem seven (h : Mixed A M) (quiet : ¬Changes A i) (lo : KiteCore.Local A M)
    (bad : A.length+M.length<2^(d+1)) :
    7 ≤ total A (flag i) := by
  rw [←classLength]
  change 7 ≤ sum3 (amount A i)
  rcases largeLetter h quiet lo bad with t|⟨v,t⟩
  · omega
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> unfold sum3 <;> omega

theorem burden (h : Mixed A M) (lo : KiteCore.Local A M) (bad : A.length+M.length<2^(d+1)) :
    7*(d+3) ≤ 7*A.length + total A (fun b => d+1-pairs b) := by
  have each (i : Fin (d+1)) : 7 ≤ 7*active A i + total A (flag i) := by
    by_cases e : Changes A i
    · simp [active,e]
    have := seven h e lo bad;omega
  have q := sumI_mono each
  rw [flat,sumI_add,sumI_mul,allFlags] at q
  have s := EmberLift.sizeSix h bad
  have t := bound (EmberLift.twice h) (by omega)
  unfold extent at t;omega

private theorem only (a f : Fin 3 → Nat) (v : Fin 3) (e : sum3 a ≤ a v)
    (k : ∀ j, a j = 0 → f j=0) : sum3 f=f v := by
  have := k 0;have := k 1;have := k 2
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    simp only [sum3] at * <;> omega

theorem concentrated (h : Mixed A M) (quiet : ¬Changes A i) (lo : KiteCore.Local A M)
    (bad : A.length+M.length<2^(d+1)) (e : A.length=7) :
    ∃ v, amount A i v=7 ∧ 20 ≤ row A i v ∧
      9*2^d ≤ CometCore.weight (bucket A i (.one v)) := by
  have t := countCap A i
  obtain ⟨v,a⟩ := (largeLetter h quiet lo bad).resolve_left (by omega)
  have k := only (amount A i) (amount A i) v (by omega) (fun _ u => u)
  have r := edgeBound h quiet (room h i lo bad)
  rw [only (amount A i) (row A i) v (by omega) (by
    intro j u
    have p := cap (bucket A i (.one j))
    change 2*row A i j+amount A i j ≤ amount A i j*amount A i j at p
    rw [u] at p;omega)] at r
  refine ⟨v,by omega,by omega,?_⟩
  have p := demand h quiet (room h i lo bad)
  rw [only (amount A i) (fun j => CometCore.weight (bucket A i (.one j))) v (by omega) (by
    intro j u
    rw [List.length_eq_zero_iff.mp (show (bucket A i (.one j)).length=0 from u)]
    unfold CometCore.weight
    rw [show bit ([] : List (Box d)) = (fun _ : Window d => 0) by funext x;simp [bit]]
    simp [census_const])] at p
  rw [show sum3 (amount A i)=7 by omega,Nat.mul_comm] at p
  exact p

private theorem traceVol (x : Window d) (b : Box (d+1)) (i : Fin (d+1)) (u : Cut) :
    vol (extendAt x i u) b = overlap u (axis b i) * vol x (shrink b i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change overlap x.1 b.1 * vol (extendAt x.2 j u) b.2 =
        overlap u (axis b.2 j) * (overlap x.1 b.1 * vol x.2 (shrink b.2 j))
      rw [ih,Nat.mul_left_comm]


open CometInd

theorem starPrice (h : Mixed A M) (i : Fin (d+1)) :
    2^d*2^d ≤ census 1 1 (fun x => bit A (extendAt x i none)) + 2^d*total M (flag i) := by
  have atX (x : Window d) : 1 ≤
      bit A (extendAt x i none) +
      sum3 (fun v => Active.count (bucket M i (.one v)) x) := by
    have t := mass_two (extendAt x i none)
    rw [←funext h,mass_add,mass_mul,mass_tally,mass_tally,classVol M] at t
    have u (v) : Active.count (bucket M i (.one v)) x % 2 =
        total (bucket M i (.one v)) (vol x) % 2 := totalMod _ _
    have := u 0;have := u 1;have := u 2
    simp only [sum3,bit] at *
    omega
  have b := census_mono 1 1 atX
  rw [←classLength]
  simp only [sum3,census_const,census_add,Active.census_count,Nat.mul_add,Nat.one_mul,
    Nat.mul_one,show 1+3*1=2*2 by decide,Nat.mul_pow] at b ⊢
  exact b


private theorem twiceStar (p : Twice A) (i : Fin (d+1)) :
    2*census 1 1 (fun x => bit A (extendAt x i none)) ≤ CometCore.weight A := by
  unfold CometCore.weight
  rw [←census_mul,Iris.lineCensus i]
  apply census_mono;intro x
  have t : total A (vol (extendAt x i none)) =
      sum3 (fun v => total A (vol (extendAt x i (some v)))) := by
    simp only [sum3,←total_plus]
    apply congrArg (total A);funext b
    simp only [traceVol,overlap,Nat.add_mul]
  have u (v) := even p (extendAt x i (some v))
  have := u 0; have := u 1; have := u 2
  simp only [sum3,bit] at *
  omega

theorem twenty (h : Mixed A M) (quiet : ¬Changes A i) (lo : KiteCore.Local A M)
    (bad : A.length+M.length<2^(d+1)) (e : A.length=7) :
    20 ≤ CometInd.edges A ∧ 9*2^(d+1) ≤ CometCore.weight A := by
  have a := seven h quiet lo bad
  have b := Nat.mul_le_mul_left (2^d) (room h i lo bad)
  have y := Nat.mul_le_mul_left (2^d) a
  have c := starPrice h i
  have r := twiceStar (EmberLift.twice h) i
  have t : 9*2^(d+1) ≤ CometCore.weight A := by rw [Nat.pow_succ];grind
  refine ⟨?_,t⟩
  have l := density (EmberLift.twice h)
  rw [e] at l
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (d+1))
  rw [Nat.mul_add] at l
  omega

end Ternary.KiteCore
