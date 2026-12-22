import Ternary.MintTable
import Ternary.LimeProfile
import Ternary.LimeChecker
import Ternary.LimeFree

/-! A recursive certificate for the second bit of any even list.
No constraint on point multiplicity other than parity is used. -/
namespace Ternary.Mint
open Lower Chart CometCore HaloAxis KiteFace KiteCore MintTable DawnMix
set_option maxHeartbeats 3200000

def SixBound : Prop :=
  ∀ {d : Nat} {A : List (Box (d+1))}, (∀ t, tally A t % 2 = 0) →
    ∀ i : Fin (d+1), (∀ b ∈ A, ∃ v, axis b i = .omitOne v) →
    (∀ v, (hue A i v).length=2) → 4*CometCore.weight A ≤ 21*2^(d+1)

theorem noUnit {D : Nat} {A : List (Box D)} (h : ∀ t, tally A t % 2 = 0) :
    A.length ≠ 1 := by
  intro m
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp m
  obtain ⟨x,p⟩ := JadeDist.inside b
  have := h x; simp [tally,p] at this

theorem pairs {d : Nat} {A : List (Box (d+1))} {i : Fin (d+1)}
    (e : total A (flag i) = 0) : ∀ b ∈ A, ∃ v, axis b i = .omitOne v := by
  intro b m
  cases q : axis b i with
  | omitOne j => exact ⟨j,rfl⟩
  | one j =>
    have f (r : Fin 3) : 2-size (.one r)=1 := by revert r;decide
    have a := CometInd.member (flag i) m
    unfold flag at a e;rw [q,f] at a;omega

theorem row (n f : Nat) (p q m : Fin 3 → Nat)
    (pos : ∀ v, 0 < p v) (eq : ∀ v, p v + m v + f = n + q v)
    (all : sum3 p + f = n) (one : sum3 q = f) :
    f+3 ≤ n ∧ sum3 m + f = 2*n ∧
      ∃ j, 3*(p j+q j) ≤ n ∧ ∀ v, 2 ≤ m v ∧ m v < n ∧ p j+q j+m v ≤ n+f ∧
        2*(p j+q j) ≤ m v+f ∧ 2*(p j+q j)+m v+f+2 ≤ 2*n := by
  have := pos 0; have := pos 1; have := pos 2
  have := eq 0; have := eq 1; have := eq 2
  unfold sum3 at *
  have k : ∃ j, p j+q j ≤ p 0+q 0 ∧ p j+q j ≤ p 1+q 1 ∧ p j+q j ≤ p 2+q 2 := by
    by_cases u : p 0+q 0 ≤ p 1+q 1 ∧ p 0+q 0 ≤ p 2+q 2
    · exact ⟨0,by omega⟩
    by_cases w : p 1+q 1 ≤ p 2+q 2
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨j,l⟩ := k
  refine ⟨by omega,by omega,j,by omega,fun v => ?_⟩
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

private theorem add (T n f b W F S : Nat) (m B : Fin 3 → Nat)
    (small : n ≤ 12) (r : f+3 ≤ n) (a : sum3 m + f = 2*n)
    (j : 3*b ≤ n) (k : ∀ v, 2 ≤ m v ∧ m v < n ∧ b+m v ≤ n+f)
    (nf : f ≠ 1) (sp : ¬ (n=6 ∧ m 0=4 ∧ m 1=4 ∧ m 2=4))
    (s : W = F + sum3 B) (h : F ≤ S + T*b)
    (u : 8*S ≤ T*rate f) (w : ∀ v, 8*B v ≤ T*rate (m v)) :
    8*W ≤ T*2*rate n := by
  have e := Nat.mul_le_mul_left T
    (step n (m 0) (m 1) (m 2) f b small nf sp (k 0) (k 1) (k 2) a r j)
  simp only [Nat.mul_add,Nat.mul_left_comm T 8,←Nat.mul_assoc T 2] at e
  have := w 0; have := w 1; have := w 2
  unfold sum3 at s;omega

theorem evenRate (six : SixBound) {D : Nat} {A : List (Box D)} (h : ∀ t, tally A t % 2 = 0)
    (small : A.length ≤ 12) : 8*CometCore.weight A ≤ 2^D*rate A.length := by
  induction D with
  | zero =>
    have t := LimeChecker.bound h (fun i => Fin.elim0 i)
    have := base _ small
    simp at t ⊢;omega
  | succ d ih =>
    by_cases ok : ∀ i : Fin (d+1), ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v
    · have := Nat.mul_le_mul_left (2^(d+1)) (base _ small)
      rw [Nat.mul_left_comm (2^(d+1)) 4] at this
      have := LimeChecker.bound h ok;omega
    have k : ∃ i : Fin (d+1), ∀ v, ∃ b ∈ A, axis b i = .omitOne v := by
      apply Classical.byContradiction;intro no
      refine ok (fun i => ?_)
      apply Classical.byContradiction;intro ng
      exact no ⟨i,fun v => Classical.byContradiction fun l =>
        ng ⟨v,fun b m e => l ⟨b,m,e⟩⟩⟩
    obtain ⟨i,hp⟩ := k
    obtain ⟨l,q,x,y⟩ := LimeProfile.general i hp
    obtain ⟨r,a,j,t,w⟩ := row A.length (total A (flag i)) (fun v => (hue A i v).length)
      (amount A i) (fun v => (restrictList A i v).length) l q x y
    have nf := noUnit (LimeFree.evenSingles h i)
    rw [LimeProfile.singles] at nf
    by_cases sp : A.length=6 ∧ (restrictList A i 0).length=4 ∧
        (restrictList A i 1).length=4 ∧ (restrictList A i 2).length=4
    · simp only [sum3] at a
      have e : total A (flag i)=0 := by omega
      have z := six h i (pairs e) (fun v => by
        have k := q v
        simp only [sum3] at y
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega)
      rw [sp.1,show rate 6=42 by rfl,Nat.mul_comm _ 42];omega
    rw [Nat.pow_succ]
    refine add _ _ _ _ _ _ _ _ (fun v => CometCore.weight (restrictList A i v))
      small r a t (fun v => ⟨(w v).1,(w v).2.1,(w v).2.2.1⟩) nf sp
      (LimeHue.splitWeight A i) (LimeFree.pure h i j) ?_ ?_
    · have e := ih (LimeFree.evenSingles h i) (by rw [LimeProfile.singles];omega)
      rw [LimeProfile.singles] at e;exact e
    intro v
    exact ih (LimeProfile.fixed h i v) (Nat.le_trans (Nat.le_of_lt (w v).2.1) small)

end Ternary.Mint
