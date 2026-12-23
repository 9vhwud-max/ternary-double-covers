import Ternary.QuartzDual

/-! Strict pricing by parity of the number of stars. The selected
windows alone have an integral slack if the ordinary list is
all-pair and short of the target price. -/
namespace Ternary.Quartz
open Lower Chart SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon
set_option maxHeartbeats 2600000
variable {d : Nat} {A : List (Box d)} {x : Window d} {i : Fin d}

variable {M : List (Box d)}

def Fills (A M : List (Box d)) := ∀ x, 1 ≤ NovaCover.mark A x + count M x

def load (A M : List (Box d)) (x : Window d) := budget A x + 2*count M x

theorem ready (p : FlareCut.Balanced A) (h : Fills A M) (x : Window d) :
    2 ≤ load A M x := by
  have := h x;have := dominates p x;unfold load;omega

theorem weighted (a : ∀ b ∈ A, bonus b=1) (M : List (Box d)) :
    census 1 1 (fun x => test x * load A M x) =
      2*(2^d*(A.length+M.length+total M bonus)) := by
  have t (x : Window d) : test x * load A M x =
      test x * count A x + 2*(test x * count M x) := by
    unfold load budget
    by_cases z : count A x=0
    · rcases binary x with w|w
      · simp [w]
      rw [ite_eq_left z,vanish a w z,w];omega
    rw [ite_eq_right z];grind
  have v : total A bonus = A.length := by
    suffices total A bonus = total A (fun _ => 1) by simpa only [total_const,Nat.one_mul] using this
    apply Nat.le_antisymm <;> apply total_le <;> intro b m <;> simp [a b m]
  simp only [t,census_add,census_mul,censusMark,v,Nat.mul_add]
  omega

private theorem collision (p : FlareCut.Balanced A) (a : ∀ b ∈ A, bonus b=1)
    (nz : 0 < A.length) (has : total M bonus ≠ 0) :
    ∃ x, 2*test (d:=d) x < test x * load A M x := by
  obtain ⟨c,m,u⟩ := CometInd.witness has
  have w : bonus c=1 := by unfold bonus at *;split at u <;> simp_all
  obtain ⟨b,g⟩ := List.exists_mem_of_length_pos nz
  obtain ⟨y,i,j⟩ := NovaDistance.meet ((complete _).mp (a _ g)) ((complete _).mp w)
  have h : 1 ≤ count A (Mixed.pointWindow y) := by
    rw [Mixed.point_count,←i]
    exact CometInd.member (fun b => hit b y) g
  have k : 1 ≤ count M (Mixed.pointWindow y) := by
    rw [Mixed.point_count,←j]
    exact CometInd.member (fun b => hit b y) m
  refine ⟨Mixed.pointWindow y,?_⟩
  have := even p (Mixed.pointWindow y)
  rw [atPointTest,load,budget];omega

theorem increment (p : FlareCut.Balanced A) (a : ∀ b ∈ A, bonus b=1)
    (nz : 0 < A.length) (h : Fills A M) (bad : A.length+M.length ≤ 2^d) :
    2^d+2 ≤ A.length+M.length+total M bonus := by
  have low (x : Window d) : 2*test x ≤ test x * load A M x := by
    rw [Nat.mul_comm 2];exact Nat.mul_le_mul_left _ (ready p h x)
  have e := census_mono 1 1 low
  rw [weighted a,census_mul,testCount] at e
  have t : 2^d+1 ≤ A.length+M.length+total M bonus := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    rw [Nat.mul_add (2^d) (2^d) 1,Nat.mul_one];omega
  obtain ⟨x,w⟩ := collision p a nz (M:=M) (by omega)
  have u := strict low w
  rw [weighted a,census_mul,testCount] at u
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_add (2^d) (2^d) 1,Nat.mul_one];omega

theorem surplus (p : FlareCut.Balanced A) (a : ∀ b ∈ A, bonus b=1)
    (nz : 0 < A.length) (h : Fills A M) (bad : A.length+M.length ≤ 2^d) :
    2*(2^d*2^d)+2^d ≤ booked A + 2*(2^d*M.length) := by
  have q (x : Window d) : test x * load A M x + 4 ≤ 2*test x + 2*load A M x := by
    have := ready p h x
    rcases binary x with e|e <;> rw [e] <;> omega
  have w := census_mono 1 1 q
  rw [census_add,weighted a,census_const,census_add,census_mul,testCount,census_mul,
    show 1+3*1=2*2 by rfl,Nat.mul_pow] at w
  unfold load at w
  rw [census_add,census_mul,census_count] at w
  have r := Nat.mul_le_mul_left (2^d) (increment p a nz h bad)
  rw [Nat.mul_add,Nat.mul_comm _ 2] at r
  unfold booked;omega

theorem pureBound (p : FlareCut.Balanced A) (a : ∀ b ∈ A, bonus b=1)
    (nz : 0 < A.length) (h : Fills A M) (bad : A.length+M.length ≤ 2^d) (k : Nat) :
    6*2^(k+1)*2^d + 3*2^(k+1) ≤ rate k A.length + 6*2^(k+1)*M.length := by
  have e := Nat.mul_le_mul_left (3*2^(k+1)) (surplus p a nz h bad)
  have b := bill p k
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

end Ternary.Quartz
