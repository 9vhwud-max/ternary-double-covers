import Ternary.FlarePickLayers

/-! Price and sharp integer bands for each tail window. -/
namespace Ternary.FlarePick
open Lower Chart DawnMix EmberPattern SupportCode
set_option maxHeartbeats 2300000
variable {α : Type} {A M : List α} {u v w : α → Side} {m : α → Nat}

theorem cheapLayer (x : wide A u) (y : wide A v) (z : wide A w)
    (h : fits A M u v w m) :
    (marked A m ≤ 2 → 9 ≤ bill M u v w m) ∧
    (marked A m ≤ 5 → 5 ≤ bill M u v w m) := by
  have a := (prices x y z h).2
  have := a 0;have := a 1;have := a 2
  have p := totalLayer A u m x
  unfold tri at p;omega

theorem bands (x : wide A u) (y : wide A v) (z : wide A w)
    (h : fits A M u v w m) :
    3 ≤ left M u v w m ∧
    (marked A m ≤ 5 → 4 ≤ left M u v w m) ∧
    (marked A m ≤ 4 → 5 ≤ left M u v w m) ∧
    (marked A m ≤ 2 → 7 ≤ left M u v w m) := by
  have a := cheapLayer x y z h
  have b := cheapLayer y z x (turn h)
  have c := cheapLayer z x y (turn (turn h))
  have g := incompatible x y z h
  have := budget M u v w m
  have := (prices x y z h).1
  have := (prices y z x (turn h)).1
  have := (prices z x y (turn (turn h))).1
  omega

def blank (k : Nat) := if k=0 then 1 else 0
def strong (k : Nat) := if k=2 ∨ 4≤k then 1 else 0

theorem spot (x : wide A u) (y : wide A v) (z : wide A w)
    (h : fits A M u v w m) :
    21 ≤ 2*marked A m + 3*left M u v w m ∧
    8+strong (marked A m) ≤ marked A m + left M u v w m + blank (marked A m) := by
  have := bands x y z h
  unfold blank strong
  split <;> split <;> omega

variable {d : Nat}

def data (x : Window d) (A : List (Box (d+3))) := marked A (tailVol x)
def holes (A : List (Box (d+3))) := census 1 1 (fun x => blank (data x A))
def surplus (A : List (Box (d+3))) := census 1 1 (fun x => strong (data x A))
def plain (M : List (Box (d+3))) :=
  total M (fun b => cheap (first b) (second b) (third b))
def free (M : List (Box (d+3))) :=
  total M (fun b => if size (first b)=2 ∧ size (second b)=2 ∧ size (third b)=2 then 1 else 0)

theorem counts (M : List (Box (d+3))) :
    plain M + free M = M.length := by
  unfold plain free
  induction M with
  | nil => rfl
  | cons b M ih =>
    rw [total_cons,total_cons,List.length_cons]
    unfold cheap at *
    split <;> omega

theorem plainTotal (M : List (Box (d+3))) :
    census 1 1 (fun x => left M first second third (tailVol x)) = 2^d*plain M := by
  unfold left tailVol plain
  induction M with
  | nil => simp [census_const]
  | cons b M ih =>
    simp only [total_cons,census_add,census_mul]
    have a : census 1 1 (fun x => vol x (tail b)%2) = 2^d := odd_count (tail b)
    rw [a,ih,Nat.mul_add];ac_rfl

variable {B N : List (Box (d+3))}

theorem rows (h : Mixed B N) (x : Window d) : fits B N first second third (tailVol x) := by
  intro i j k
  change (tr B x i j k + 2*tr N x i j k)%4 = 2
  have e (t : Point d) : tally B (i,j,k,t) + 2*tally N (i,j,k,t) = 2 := h _
  rw [projectedTrace,projectedTrace,←mass_mul,←mass_add,funext e,mass_two]

theorem price (h : Mixed B N) (p : Pairs B) :
    21*2^d ≤ 2*B.length + 3*plain N ∧
    8*4^d + surplus B ≤ 2^d*(B.length+plain N) + holes B := by
  have s (x : Window d) := spot (u:=first) (v:=second) (w:=third)
    (fun b n => (p b n).1) (fun b n => (p b n).2.1) (fun b n => (p b n).2.2) (rows h x)
  have a := census_mono 1 1 (fun x => (s x).1)
  have b := census_mono 1 1 (fun x => (s x).2)
  rw [census_const,census_add,census_mul,census_mul,marksTotal,plainTotal] at a
  rw [census_add,census_const,census_add,census_add,marksTotal,plainTotal] at b
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    rw [show 1+3*1=2*2 by rfl,Nat.mul_pow] at a
    grind
  rw [Nat.mul_add]
  exact b

theorem enough (h : Mixed B N) (p : Pairs B)
    (c : 3*2^d ≤ B.length+3*free N ∨ holes B ≤ surplus B + 2^d*free N) :
    2^(d+3) ≤ B.length + N.length := by
  have a := price h p
  have b := counts N
  rw [Nat.pow_add]
  rcases c with c|c
  · omega
  have y := a.2
  rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow],Nat.mul_add] at y
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←b,Nat.mul_add,Nat.mul_add]
  rw [show 2^d * (2^d*2^3)=8*(2^d*2^d) by grind]
  omega

end Ternary.FlarePick
