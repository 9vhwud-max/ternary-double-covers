import Ternary.EmberPatternNine
import Ternary.SupportCodeCount
namespace Ternary.EmberPattern
open Lower Chart DawnMix SupportCode
set_option maxHeartbeats 1500000

def fuel (n : Nat) := if n%4 = 0 then 0 else 1
theorem fuelAdd (a b : Nat) : fuel (a+b) ≤ fuel a + fuel b := by
  unfold fuel;split <;> split <;> split <;> omega

theorem monotone {A B : Array3} (h : ∀ i j k, A i j k ≤ B i j k) :
    cube A ≤ cube B := by
  have m {f g : I → Nat} (s : ∀ i, f i ≤ g i) : tri f ≤ tri g :=
    Nat.add_le_add (Nat.add_le_add (s 0) (s 1)) (s 2)
  exact m fun i => m fun j => m (h i j)

theorem cubeAdd (A B : Array3) :
    cube (fun i j k => A i j k + B i j k) = cube A + cube B := by
  simp only [cube,tri];omega

theorem test {α : Type} {L : List α} {u v w : α → Side} {m : α → Nat} {R : Array3}
    (h : wide L u) (p : wide L v) (q : wide L w)
    (a : ∀ i j k, (arr L u v w m i j k + R i j k)%4 = 2) :
    9 ≤ marked L m + cube (fun i j k => fuel (R i j k)) := by
  by_cases e : ∀ i j k, arr L u v w m i j k%2 = 0
  · refine evenNine h p q ?_
    intro i j k;have := a i j k;have := e i j k
    simp only [fuel];split <;> omega
  obtain ⟨i,j,k,y⟩ := (show ∃ i j k, arr L u v w m i j k%2 = 1 from by
    apply Classical.byContradiction;intro n
    exact e (fun i j k => by have m0 : arr L u v w m i j k%2 ≠ 1 := fun t => n ⟨i,j,k,t⟩;omega))
  obtain ⟨l,r,s⟩ := evenLines (m:=m) h p q
  have z := minimum _ l r s i j k y
  have t := occupied y
  have o : cube (fun i j k => arr L u v w m i j k%2) ≤ cube (fun i j k => fuel (R i j k)) := by
    apply monotone;intro x y z;have := a x y z
    unfold fuel;split <;> omega
  omega

variable {d : Nat} {A S M : List (Box (d+3))}

def first (b : Box (d+3)) : Side := b.1
def second (b : Box (d+3)) : Side := b.2.1
def third (b : Box (d+3)) : Side := b.2.2.1
def tailVol (x : Window d) (b : Box (d+3)) := vol x (tail b)
def prefixSize (b : Box (d+3)) := size b.1 * size b.2.1 * size b.2.2.1

def tr (L : List (Box (d+3))) (x : Window d) := arr L first second third (tailVol x)
def residualFee (S M : List (Box (d+3))) (x : Window d) :=
  cube fun i j k => fuel (tr S x i j k + 2*tr M x i j k)
def fee (S M : List (Box (d+3))) := census 1 1 (residualFee S M)

theorem projectedTrace (L : List (Box (d+3))) (x : Window d) (i j k : I) :
    tr L x i j k = mass x (fun t => tally L (i,j,k,t)) := by
  induction L with
  | nil =>
    have z := mass_mul x 0 (fun _ => 1)
    simpa [tr,arr,tally] using z.symm
  | cons b L ih =>
    have w (t : Point d) : tally (b::L) (i,j,k,t) = (first b).hit i *
        (second b).hit j * (third b).hit k * hit (tail b) t + tally L (i,j,k,t) := by
      simp [tally,hit,first,second,third,tail,Nat.mul_assoc]
    unfold tr arr tailVol at *
    rw [funext w,mass_add,mass_mul,mass_hit,total_cons,ih]

theorem traceSheet (h : Mixed (A++S) M) (p : Pairs A) (x : Window d) :
    9 ≤ marked A (tailVol x) + residualFee S M x := by
  have z : ∀ i j k : I,
      (tr A x i j k + (tr S x i j k + 2*tr M x i j k)) % 4 = 2 := by
    intro i j k
    have e (t : Point d) : tally A (i,j,k,t) + (tally S (i,j,k,t) + 2*tally M (i,j,k,t)) = 2 := by
      rw [←Nat.add_assoc,←Cycle.count_join A S (i,j,k,t)];exact h _
    rw [projectedTrace,projectedTrace,projectedTrace,←mass_mul,←mass_add,←mass_add,
      funext e,mass_two]
  exact test (u:=first) (v:=second) (w:=third)
    (fun b m => (p b m).1) (fun b m => (p b m).2.1) (fun b m => (p b m).2.2) z

theorem marksTotal (A : List (Box (d+3))) :
    census 1 1 (fun x => marked A (tailVol x)) = 2^d*A.length := by
  unfold marked tailVol
  induction A with
  | nil => simp [census_const]
  | cons b A ih =>
    simp only [total_cons,census_add,List.length_cons]
    have t : census 1 1 (fun x => vol x (tail b) % 2) = 2^d := odd_count (tail b)
    rw [t,ih,Nat.mul_succ,Nat.add_comm]

/-- Joint charge on the actual residual traces, with arbitrary activity. -/
theorem globalFee (h : Mixed (A++S) M) (p : Pairs A) :
    9*4^d ≤ 2^d * A.length + fee S M := by
  have t := census_mono 1 1 (traceSheet h p)
  rw [census_const,census_add,marksTotal] at t
  exact t

end Ternary.EmberPattern
