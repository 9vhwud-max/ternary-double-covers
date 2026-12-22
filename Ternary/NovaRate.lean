import Ternary.NovaChain
import Ternary.NovaTable
import Ternary.MintRate

/-! Simultaneous prices for arbitrary even lists. -/
namespace Ternary.Nova
open Lower Chart DawnMix HaloAxis KiteFace KiteCore MintDual
set_option maxHeartbeats 3200000

theorem profile (n f : Nat) (p q m : Fin 3 → Nat)
    (eq : ∀ v, p v + m v + f = n + q v)
    (all : f + sum3 m = 2*n) (one : sum3 q = f) :
    ∃ j, 3*p j + f ≤ n ∧ ∀ v, 2*p j ≤ m v := by
  have := eq 0;have := eq 1;have := eq 2
  unfold sum3 at *
  have k : ∃ j, p j ≤ p 0 ∧ p j ≤ p 1 ∧ p j ≤ p 2 := by
    by_cases u : p 0 ≤ p 1 ∧ p 0 ≤ p 2
    · exact ⟨0,by omega⟩
    by_cases w : p 1 ≤ p 2
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨j,l⟩ := k
  refine ⟨j,by omega,fun v => ?_⟩
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

private theorem add (T n f b W F S : Nat) (m B : Fin 3 → Nat)
    (pos : 0 < T) (s : n ≤ 14) (l : 2 ≤ f ∧ f < n) (a : f + sum3 m = 2*n)
    (j : 3*b+f ≤ n) (k : ∀ v, 2*b ≤ m v ∧ m v < n)
    (sp : W = F + sum3 B) (h : F ≤ S + T*b)
    (u : 16*S ≤ T*basic f) (w : ∀ v, 16*B v ≤ T*basic (m v)) :
    16*W ≤ T*2*basic n ∧ (13 ≤ n → 3 ≤ f → W < (n+1)*(T*2)) := by
  unfold sum3 at a sp
  have e := table n (m 0) (m 1) (m 2) f b s (k 0) (k 1) (k 2) (by omega) l j
  have := w 0; have := w 1; have := w 2
  constructor
  · have t := Nat.mul_le_mul_left T e.1
    simp only [Nat.mul_add,Nat.mul_left_comm T 16,←Nat.mul_assoc T 2] at t
    omega
  intro g z
  have t := Nat.mul_lt_mul_of_pos_left (e.2 g z) pos
  rw [Nat.mul_left_comm T 32] at t
  rw [Nat.mul_comm (n+1),Nat.mul_right_comm T 2]
  simp only [Nat.mul_add,Nat.mul_left_comm T 16] at t ⊢
  omega

def Bound (d : Nat) : Prop :=
  ∀ {A : List (Box d)}, (∀ t, tally A t % 2 = 0) → A.length ≤ 14 →
    16*NovaCover.weight A ≤ 2^d*basic A.length

private theorem step {d} {A : List (Box (d+1))} (ih : Bound d)
    (p : ∀ t, tally A t % 2 = 0) (s : A.length ≤ 14) (i : Fin (d+1))
    (f : 2 ≤ total A (flag i) ∧ total A (flag i) < A.length)
    (c : ∀ v, (restrictList A i v).length < A.length) :
    16*NovaCover.weight A ≤ 2^(d+1)*basic A.length ∧
    (13 ≤ A.length → 3 ≤ total A (flag i) → NovaCover.weight A < (A.length+1)*2^(d+1)) := by
  have e := NovaCover.lengths A i
  rw [LimeProfile.singles] at e
  obtain ⟨j,t,w⟩ := profile A.length (total A (flag i)) (fun v => (hue A i v).length)
    (amount A i) (fun v => (restrictList A i v).length)
    (LimeProfile.balance A i) e (classLength A i)
  rw [Nat.pow_succ]
  refine add _ _ _ _ _ _ _ _ (fun v => NovaCover.weight (restrictList A i v))
    (Nat.two_pow_pos d) s f e t (fun v => ⟨w v,c v⟩)
    (NovaCover.split A i) (NovaCover.charge p i j) ?_ ?_
  · have u := ih (LimeFree.evenSingles p i) (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles] at u;exact u
  intro v
  exact ih (LimeProfile.fixed p i v) (Nat.le_trans (Nat.le_of_lt (c v)) s)

theorem rate (D : Nat) : Bound D := by
  induction D with
  | zero =>
    intro A p s
    exact NovaChain.upper p (fun i => Fin.elim0 i) s
  | succ d ih =>
    intro A p s
    apply Classical.byContradiction;intro no
    apply no
    refine NovaChain.upper p ?_ s
    intro i tri
    apply Mint.pairs
    obtain ⟨l,q,x,y⟩ := LimeProfile.general i tri
    obtain ⟨r,a,j,t,w⟩ := Mint.row A.length (total A (flag i)) (fun v => (hue A i v).length)
      (amount A i) (fun v => (restrictList A i v).length) l q x y
    have nf := Mint.noUnit (LimeFree.evenSingles p i)
    rw [LimeProfile.singles] at nf
    by_cases k : 2 ≤ total A (flag i)
    · exact False.elim (no (step ih p s i ⟨k,by omega⟩ (fun v => (w v).2.1)).1)
    omega

theorem strict {d} {A : List (Box (d+1))} (p : ∀ t, tally A t % 2 = 0)
    (s : 13 ≤ A.length ∧ A.length ≤ 14) (i : Fin (d+1))
    (f : 3 ≤ total A (flag i) ∧ total A (flag i) < A.length)
    (c : ∀ v, (restrictList A i v).length < A.length) :
    CometCore.weight A < (A.length+1)*2^(d+1) :=
  Nat.lt_of_le_of_lt (NovaCover.dominates A)
    ((step (rate d) p s.2 i (by omega) c).2 s.1 f.1)

end Ternary.Nova
