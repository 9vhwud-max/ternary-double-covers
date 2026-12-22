import Ternary.MintRate

/-! Certificates for the non-pure tricolour branch at sizes thirteen and fourteen. -/
namespace Ternary.MintLarger
open Lower Chart CometCore HaloAxis KiteFace KiteCore
set_option maxHeartbeats 5200000

def R (n : Nat) := if n=13 then 119 else if n=14 then 127 else MintTable.rate n

def cap (n : Nat) := if n=13 then 232 else 253

private def test (n x y z : Nat) : Bool :=
  if 2 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z < n ∧ n+3 ≤ x+y+z ∧ x+y+z+2 ≤ 2*n then
    let f := 2*n-(x+y+z)
    let b := min (min (n/3) (n+f-z)) (min ((x+f)/2) ((x+y-2)/2))
    R f+8*b+(R x+R y+R z) ≤ cap n
  else true

private theorem certificate (n : Nat) (s : n=13 ∨ n=14) :
    ∀ z : Fin n, ∀ y : Fin (z.val+1), ∀ x : Fin (y.val+1),
    test n x.val y.val z.val = true := by
  rcases s with rfl|rfl <;> decide +kernel

private theorem sorted (n x y z f b : Nat) (s : n=13 ∨ n=14)
    (a : 2 ≤ x) (j : x ≤ y) (k : y ≤ z) (l : z < n)
    (d : x+y+z+f=2*n) (u : 2 ≤ f) (v : f+3 ≤ n)
    (t : 3*b ≤ n) (p : b+z ≤ n+f) (q : 2*b ≤ x+f) (r : 2*b+z+f+2 ≤ 2*n) :
    R f+8*b+(R x+R y+R z) ≤ cap n := by
  have h : test n x y z = true := certificate n s ⟨z,l⟩
    ⟨y,Nat.lt_succ_of_le k⟩ ⟨x,Nat.lt_succ_of_le j⟩
  unfold test at h
  rw [ite_eq_left (by omega),show 2*n-(x+y+z)=f by omega] at h
  simp only [decide_eq_true_eq] at h
  omega

private def fits (n f b x : Nat) := 2 ≤ x ∧ x < n ∧ b+x ≤ n+f ∧
    2*b ≤ x+f ∧ 2*b+x+f+2 ≤ 2*n

private theorem step (n x y z f b : Nat) (s : n=13 ∨ n=14)
    (hx : fits n f b x) (hy : fits n f b y) (hz : fits n f b z)
    (d : x+y+z+f=2*n) (u : 2 ≤ f) (v : f+3 ≤ n) (t : 3*b ≤ n) :
    R f+8*b+(R x+R y+R z) ≤ cap n := by
  unfold fits at *
  have r (i j k : Nat) (q : 2 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k < n ∧ i+j+k+f=2*n ∧
      b+k ≤ n+f ∧ 2*b ≤ i+f ∧ 2*b+k+f+2 ≤ 2*n) :=
    sorted n i j k f b s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 u v t
      q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2
  rcases (show (x≤y ∧ y≤z) ∨ (x≤z ∧ z≤y) ∨ (y≤x ∧ x≤z) ∨
    (y≤z ∧ z≤x) ∨ (z≤x ∧ x≤y) ∨ (z≤y ∧ y≤x) by omega) with w|w|w|w|w|w
  · exact r x y z (by omega)
  · have := r x z y (by omega);omega
  · have := r y x z (by omega);omega
  · have := r y z x (by omega);omega
  · have := r z x y (by omega);omega
  · have := r z y x (by omega);omega

private theorem add (n T f b W F S : Nat) (m B : Fin 3 → Nat) (sz : n=13 ∨ n=14)
    (k : ∀ v, fits n f b (m v)) (d : sum3 m + f = 2*n)
    (u : 2 ≤ f) (v : f+3 ≤ n) (t : 3*b ≤ n)
    (s : W = F + sum3 B) (h : F ≤ S + T*b)
    (a : 8*S ≤ T*R f) (w : ∀ j, 8*B j ≤ T*R (m j)) :
    8*W ≤ T*cap n := by
  have e := Nat.mul_le_mul_left T
    (step n (m 0) (m 1) (m 2) f b sz (k 0) (k 1) (k 2) d u v t)
  simp only [Nat.mul_add,Nat.mul_left_comm T 8] at e
  have := w 0;have := w 1;have := w 2
  unfold sum3 at s;omega

variable {d : Nat} {A : List (Box (d+1))}

theorem mixedSharp (p : ∀ t, tally A t % 2 = 0) (s : A.length=13 ∨ A.length=14)
    (i : Fin (d+1)) (tri : ∀ v, ∃ b ∈ A, axis b i = .omitOne v)
    (u : 2 ≤ total A (flag i))
    (ih : ∀ B : List (Box d), (∀ t, tally B t % 2 = 0) → B.length < A.length →
      8*CometCore.weight B ≤ 2^d*R B.length) :
    8*CometCore.weight A ≤ 2^d*cap A.length := by
  obtain ⟨l,q,x,y⟩ := LimeProfile.general i tri
  obtain ⟨r,a,j,t,w⟩ := Mint.row A.length (total A (flag i)) (fun v => (hue A i v).length)
    (amount A i) (fun v => (restrictList A i v).length) l q x y
  refine add _ _ _ _ _ _ _ (fun v => (restrictList A i v).length)
    (fun v => CometCore.weight (restrictList A i v)) s w a u r t
    (LimeHue.splitWeight A i) (LimeFree.pure p i j) ?_ ?_
  · have e := ih _ (LimeFree.evenSingles p i) (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles] at e;exact e
  intro v
  exact ih _ (LimeProfile.fixed p i v) (w v).2.1

theorem mixed (p : ∀ t, tally A t % 2 = 0) (s : A.length=13 ∨ A.length=14)
    (i : Fin (d+1)) (tri : ∀ v, ∃ b ∈ A, axis b i = .omitOne v)
    (u : 2 ≤ total A (flag i))
    (ih : ∀ B : List (Box d), (∀ t, tally B t % 2 = 0) → B.length < A.length →
      8*CometCore.weight B ≤ 2^d*R B.length) :
    8*CometCore.weight A ≤ 2^(d+1)*R A.length := by
  have k : cap A.length ≤ 2*R A.length := by
    rcases s with a|a <;> rw [a] <;> decide
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact Nat.le_trans (mixedSharp p s i tri u ih) (Nat.mul_le_mul_left _ k)

end Ternary.MintLarger
