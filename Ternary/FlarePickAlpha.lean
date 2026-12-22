import Ternary.FlarePickPrice

/-! Interpolating the mask prices with the three mixed slice bounds. -/
namespace Ternary.FlarePick
open Lower Chart DawnMix EmberPattern SupportCode
set_option maxHeartbeats 2200000
variable {α : Type} (M : List α) (u v w : α → Side) (m : α → Nat)

def singles (a b c : Side) := (2-size a)+(2-size b)+(2-size c)
def tax := total M fun b => singles (u b) (v b) (w b) * (m b%2)
def planeSum := planeBill M u v w m + planeBill M v w u m + planeBill M w u v m
def lineSum := bill M u v w m + bill M v w u m + bill M w u v m

private theorem sizes (s : Side) : size s = 1 ∨ size s = 2 := by
  cases s with
  | one a | omitOne a => revert a;decide

theorem toll :
    planeSum M u v w m ≤ tax M u v w m ∧
    2*planeSum M u v w m + lineSum M u v w m ≤ 4*tax M u v w m := by
  induction M with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a M ih =>
    simp only [planeSum,lineSum,bill,planeBill,tax,total_cons] at *
    rcases sizes (u a) with x|x <;> rcases sizes (v a) with y|y <;>
      rcases sizes (w a) with z|z <;> simp [l,r,singles,x,y,z] at * <;> omega

variable {A M : List α} {u v w : α → Side} {m : α → Nat}

theorem opposite (x : wide A u) (y : wide A v) (z : wide A w)
    (h : fits A M u v w m) (k : marked A m ≤ 3) :
    9 ≤ bill M u v w m ∨ 9 ≤ bill M v w u m := by
  by_cases b : 9 ≤ bill M u v w m
  · exact Or.inl b
  have a := lines x z h
  have e := (sums M u v w m).1
  have f : ∃ j, row M u v w m j = 1 := by
    have := (a 0).1;have := (a 1).1;have := (a 2).1
    unfold tri at e
    by_cases t : row M u v w m 0 = 1
    · exact ⟨0,t⟩
    by_cases s : row M u v w m 1 = 1
    · exact ⟨1,s⟩
    exact ⟨2,by omega⟩
  obtain ⟨j,q⟩ := f
  have := (a j).2 0;have := (a j).2 1;have := (a j).2 2
  have t := byCol A u v m x j
  simp only [tri] at t
  have := (prices y z x (turn h)).2 j
  omega

theorem combined (x : wide A u) (y : wide A v) (z : wide A w)
    (h : fits A M u v w m) :
    45 ≤ 3*(marked A m + left M u v w m) + 2*tax M u v w m := by
  have a := cheapLayer x y z h
  have b := cheapLayer y z x (turn h)
  have c := cheapLayer z x y (turn (turn h))
  have t := toll M u v w m
  have u1 := (prices x y z h).1
  have v1 := (prices y z x (turn h)).1
  have w1 := (prices z x y (turn (turn h))).1
  have q := bands x y z h
  unfold planeSum lineSum at t
  by_cases k : marked A m ≤ 3
  · have := opposite x y z h k
    have := opposite y z x (turn h) k
    have := opposite z x y (turn (turn h)) k
    omega
  omega

variable {d : Nat}

def alpha (M : List (Box (d+3))) :=
  total M (fun b => singles (first b) (second b) (third b))

theorem taxTotal (M : List (Box (d+3))) :
    census 1 1 (fun x => tax M first second third (tailVol x)) = 2^d*alpha M := by
  unfold tax tailVol alpha
  induction M with
  | nil => simp [census_const]
  | cons b M ih =>
    simp only [total_cons,census_add,census_mul]
    have a : census 1 1 (fun x => vol x (tail b)%2) = 2^d := odd_count (tail b)
    rw [a,ih,Nat.mul_add];ac_rfl

theorem combinedGlobal {B N : List (Box (d+3))} (h : Mixed B N) (p : Pairs B) :
    45*2^d ≤ 3*(B.length + plain N) + 2*alpha N := by
  have s (x : Window d) := combined (u:=first) (v:=second) (w:=third)
    (fun b n => (p b n).1) (fun b n => (p b n).2.1) (fun b n => (p b n).2.2) (rows h x)
  have a := census_mono 1 1 s
  rw [census_const,census_add,census_mul,census_mul,census_add,marksTotal,plainTotal,taxTotal,
    show 1+3*1=2*2 by rfl,Nat.mul_pow] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

end Ternary.FlarePick
