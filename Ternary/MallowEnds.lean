import Ternary.MallowThree

/-! Numerical consequences of the three different cuts of the same 3-table. -/
namespace Ternary.Mallow
open Lower Chart Joint Support Xylem Wren
open Active (Modular)
set_option maxHeartbeats 350000
set_option maxRecDepth 4096

def bars (x : P3) : Prop :=
  (c30 x = 0 → c31 x = 5 → 2 ≤ c32 x) ∧
  (c30 x = 2 → c31 x = 4 → 1 ≤ c32 x)

/-- Opposite two-element support must pay for a singleton support. -/
def across (x : P3) : Prop :=
    2*x.1.1.2 ≤ 3*x.2.2.1 ∧ 2*x.1.2.1 ≤ 3*x.2.1.2 ∧ 2*x.2.1.1 ≤ 3*x.1.2.2

def aligned (x : P3) : Prop :=
    x.1.1.2%3 = 0 ∧ x.1.2.1%3 = 0 ∧ x.2.1.1%3 = 0

private theorem expense {a i j p k q : Nat} (r : row a i j p k q) :
    18 ≤ 3*a+6*i+2*(j+k)+4*(p+q) := by
  have := r.1
  omega

private theorem gap {a i j p k q : Nat} (r : row a i j p k q)
    (h : a = 2) (hp : p = 0) (hq : q = 0) : 2 ≤ i ∨ 3 ≤ j ∨ 3 ≤ k := by
  have := r.1
  omega

private theorem bars_of {x : P3} (r : Rows x) : bars x := by
  obtain ⟨⟨⟨a,i⟩,j,p⟩,⟨k,q⟩,s,_⟩ := x
  change Nat at i j k p q s
  simp only [Rows,c30,P0] at r
  obtain ⟨ri,rj,rk,u⟩ := r
  have vi := expense ri
  have vj := expense rj
  have vk := expense rk
  simp only [bars,c30,c31,c32,P0]
  constructor
  · intro ha hb
    obtain ⟨ni,nj,nk⟩ := u ha
    have z : i=0 ∨ j=0 ∨ k=0 := by omega
    rcases z with h|h|h <;> omega
  · intro ha hb
    apply Nat.le_of_not_lt
    intro c
    have hi : i≠0 := by omega
    have hj : j≠0 := by omega
    have hk : k≠0 := by omega
    have ei := gap ri ha (by omega) (by omega)
    have ej := gap rj ha (by omega) (by omega)
    omega

private theorem opposite {x : P3} (r : Rows x) (a : c30 x = 0)
    (b : c31 x = 3) : aligned x ∧ (c32 x ≤ 5 → across x) := by
  obtain ⟨⟨⟨o,i⟩,j,p⟩,⟨k,q⟩,s,_⟩ := x
  change Nat at i j k p q s
  simp only [Rows,c30,c31,P0] at r a b
  obtain ⟨ri,rj,rk,u⟩ := r
  obtain ⟨ni,nj,nk⟩ := u a
  have cases3 : (i=3 ∧ j=0 ∧ k=0) ∨ (i=0 ∧ j=3 ∧ k=0) ∨ (i=0 ∧ j=0 ∧ k=3) := by omega
  have vi := expense ri
  have vj := expense rj
  have vk := expense rk
  simp only [aligned,c32,across,P0]
  rcases cases3 with ⟨ei,ej,ek⟩|⟨ei,ej,ek⟩|⟨ei,ej,ek⟩
  · have := rj.2.2 a ej ek; omega
  · have := ri.2.2 a ei ek; omega
  · have := ri.2.1 a ei ej; omega

structure Face (x : P3) : Prop where
  floor : 11 ≤ wt x
  even : c30 x % 2 = 0
  blank : c30 x = 0 → 3 ≤ c31 x
  opt : wt x = 11 → x ∈ small11
  residual : bars x
  empty : c30 x ≤ 2 → c32 x = 0 → 14 ≤ c30 x + 2*c31 x
  thin : c30 x = 0 → c31 x = 3 →
    aligned x ∧ 4 ≤ c32 x ∧ (c32 x ≤ 5 → across x)

theorem face {L : List (Box 3)} (h : Modular L) : Face (raw3 L) := by
  have lr := low3 h
  obtain ⟨key,corner⟩ := layer3 h
  have r := rows_raw h
  have bar := bars_of r
  refine ⟨?_,?_,?_,three_opt h,bar,?_,?_⟩
  · rw [wt_raw]; exact Active.Modular.sound cert3 h
  · simp only [P0] at *; omega
  · simp only [P0] at *; omega
  · obtain ⟨i,j⟩ := bar
    have force (a b c : Nat) (k : 54 ≤ 9*a+10*b+6*c)
        (l : (a+2*b)%4=2) (u : a=0 → b=5 → 2≤c) (v : a=2 → b=4 → 1≤c)
        (ha : a ≤ 2) (hc : c=0) : 14 ≤ a+2*b := by
      by_cases t : a=0
      · have : b ≠ 5 := by intro e; have := u t e; omega
        omega
      · have : b ≠ 4 := by intro e; have := v (by omega) e; omega
        omega
    exact force _ _ _ key lr i j
  · intro a b
    obtain ⟨i,j⟩ := opposite r a b
    refine ⟨i,?_,j⟩
    simp only [P0] at *; omega

end Ternary.Mallow
