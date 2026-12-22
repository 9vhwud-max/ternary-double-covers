import Ternary.MintRate
import Ternary.MintPure

/-! All tricolour axes are pure in a first twelve-ordinary violation. -/
namespace Ternary.MintClean
open Lower Chart CometCore HaloAxis KiteFace KiteCore MintTable DawnMix
set_option maxHeartbeats 5200000

private def test (x y z : Nat) : Bool :=
  if 2 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z < 12 ∧ 15 ≤ x+y+z ∧ x+y+z ≤ 21 then
    let f := 24-(x+y+z)
    let b := min (min 4 (12+f-z)) (min ((x+f)/2) ((x+y-2)/2))
    rate f+8*b+(rate x+rate y+rate z) ≤ 207
  else true

private theorem certificate : ∀ z : Fin 12, ∀ y : Fin (z.val+1), ∀ x : Fin (y.val+1),
    test x.val y.val z.val = true := by decide +kernel

private theorem sorted (x y z f b : Nat) (a : 2 ≤ x) (j : x ≤ y) (k : y ≤ z)
    (l : z < 12) (d : x+y+z+f=24) (u : 3 ≤ f) (v : f ≤ 9)
    (t : 3*b ≤ 12) (p : b+z ≤ 12+f) (q : 2*b ≤ x+f) (r : 2*b+z+f+2 ≤ 24) :
    rate f+8*b+(rate x+rate y+rate z) ≤ 207 := by
  have h : test x y z = true := certificate ⟨z,l⟩ ⟨y,Nat.lt_succ_of_le k⟩ ⟨x,Nat.lt_succ_of_le j⟩
  unfold test at h
  rw [ite_eq_left (by omega),show 24-(x+y+z)=f by omega] at h
  simp only [decide_eq_true_eq] at h
  omega

private def fits (v f b : Nat) := 2 ≤ v ∧ v < 12 ∧ b+v ≤ 12+f ∧
    2*b ≤ v+f ∧ 2*b+v+f+2 ≤ 24

private theorem step (x y z f b : Nat) (hx : fits x f b) (hy : fits y f b) (hz : fits z f b)
    (d : x+y+z+f=24) (u : 3 ≤ f) (v : f ≤ 9) (t : 3*b ≤ 12) :
    rate f+8*b+(rate x+rate y+rate z) ≤ 207 := by
  unfold fits at *
  have r (i j k : Nat) (q : 2 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k < 12 ∧ i+j+k+f=24 ∧
      b+k ≤ 12+f ∧ 2*b ≤ i+f ∧ 2*b+k+f+2 ≤ 24) :=
    sorted i j k f b q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 u v t
      q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2
  rcases (show (x≤y ∧ y≤z) ∨ (x≤z ∧ z≤y) ∨ (y≤x ∧ x≤z) ∨
    (y≤z ∧ z≤x) ∨ (z≤x ∧ x≤y) ∨ (z≤y ∧ y≤x) by omega) with w|w|w|w|w|w
  · exact r x y z (by omega)
  · have := r x z y (by omega);omega
  · have := r y x z (by omega);omega
  · have := r y z x (by omega);omega
  · have := r z x y (by omega);omega
  · have := r z y x (by omega);omega

private theorem add (T f b W F S : Nat) (m B : Fin 3 → Nat)
    (k : ∀ v, fits (m v) f b) (d : sum3 m + f = 24)
    (u : 3 ≤ f) (v : f ≤ 9) (t : 3*b ≤ 12)
    (s : W = F + sum3 B) (h : F ≤ S + T*b)
    (a : 8*S ≤ T*rate f) (w : ∀ j, 8*B j ≤ T*rate (m j)) :
    8*W ≤ 207*T := by
  have e := Nat.mul_le_mul_left T
    (step (m 0) (m 1) (m 2) f b (k 0) (k 1) (k 2) d u v t)
  simp only [Nat.mul_add,Nat.mul_left_comm T 8] at e
  have := w 0;have := w 1;have := w 2
  unfold sum3 at s;omega

theorem mixedAxis (six : Mint.SixBound) {d : Nat} {A : List (Box (d+1))}
    (p : ∀ t, tally A t % 2 = 0) (s : A.length = 12) (i : Fin (d+1))
    (tri : ∀ v, ∃ b ∈ A, axis b i = .omitOne v) (u : 3 ≤ total A (flag i)) :
    8*CometCore.weight A ≤ 207*2^d := by
  obtain ⟨l,q,x,y⟩ := LimeProfile.general i tri
  obtain ⟨r,a,j,t,w⟩ := Mint.row A.length (total A (flag i)) (fun v => (hue A i v).length)
    (amount A i) (fun v => (restrictList A i v).length) l q x y
  rw [s] at r a t w
  refine add _ _ _ _ _ _ (fun v => (restrictList A i v).length)
    (fun v => CometCore.weight (restrictList A i v)) w a u (by omega) t
    (LimeHue.splitWeight A i) (LimeFree.pure p i j) ?_ ?_
  · have e := Mint.evenRate six (LimeFree.evenSingles p i) (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles] at e;exact e
  intro v
  exact Mint.evenRate six (LimeProfile.fixed p i v) (Nat.le_of_lt (w v).2.1)

theorem clean {d : Nat} {A M : List (Box d)} (six : Mint.SixBound)
    (h : Mixed A M) (s : A.length = 12) (bad : A.length+M.length < 2^d)
    (lo : ∀ B N : List (Box d), Mixed B N → B.length ≤ 11 → 2^d ≤ B.length+N.length) :
    MintPure.Clean A := by
  cases d with
  | zero => intro i;exact Fin.elim0 i
  | succ n =>
    intro i tri
    have p (t) : tally A t % 2 = 0 := by have := h t;omega
    have f1 := Mint.noUnit (LimeFree.evenSingles p i)
    rw [LimeProfile.singles] at f1
    have f2 := MintPure.notTwo h s bad lo i
    apply Mint.pairs
    by_cases z : 3 ≤ total A (flag i)
    · have b := mixedAxis six p s i tri z
      have := Lime.demand h (k:=1) (by omega)
      rw [s,Nat.pow_succ] at this
      have := Nat.two_pow_pos n;omega
    omega

end Ternary.MintClean
