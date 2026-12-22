import Ternary.EmberPattern
/-! Two different directions of the residual trace can be used in
place of the pointwise support. A cheap projection in one direction
forces an expensive projection in the other direction. -/
namespace Ternary.Flare
open Lower Chart DawnMix EmberPattern
set_option maxHeartbeats 2200000
variable {α : Type} {L : List α} {u v w : α → Side} {m : α → Nat} {R : Array3}

def row (R : Array3) (j : I) := tri fun k => fuel (tri fun i => R i j k)
def lines (R : Array3) := tri (row R)
def odds (R : Array3) := cube fun i j k => R i j k % 2
def price2 (R : Array3) :=
  if odds R = 0 then lines R + lines (EmberPattern.flip R) else 2*odds R

def sheet (L : List α) (u v w : α → Side) (m : α → Nat) (R : Array3) :=
  ∀ i j k, (arr L u v w m i j k + R i j k)%4 = 2

theorem swapSheet (a : sheet L u v w m R) : sheet L v u w m (EmberPattern.flip R) := by
  have e : arr L v u w m = EmberPattern.flip (arr L u v w m) := by
    funext i j k
    unfold arr EmberPattern.flip;apply congrArg (total L);funext b;ac_rfl
  unfold sheet;rw [e];exact fun i j k => a j i k

private theorem ok (n : Nat) : n%4 = 0 ∨ 1 ≤ fuel n := by
  unfold fuel;split <;> omega

theorem planeLow (h : wide L u) (q : wide L w) (a : sheet L u v w m R)
    (j : I) : 1 ≤ row R j := by
  have y := evenPlane L u v w m h q j
  have z (k : I) : (tri (fun i => arr L u v w m i j k) + tri (fun i => R i j k))%4 = 2 := by
    have := a 0 j k;have := a 1 j k;have := a 2 j k;simp only [tri];omega
  have := z 0; have := z 1; have := z 2
  unfold plane at y
  have o (k) := ok (tri fun i => R i j k)
  have := o 0;have := o 1;have := o 2
  simp only [row,tri] at *
  omega

theorem offer (h : wide L u) (q : wide L w) (a : sheet L u v w m R)
    (z : ∀ i j k, R i j k % 2 = 0) (i j : I) :
    3 ≤ row R j + 2*flow L u v m i j := by
  have f (k : I) : 1 ≤ fuel (tri fun i => R i j k) + stream L u v w m i j k := by
    have g := streamMod L u v w m h i j k
    have := a i j k;have := z i j k
    have := a 0 j k;have := a 1 j k;have := a 2 j k
    have := ok (tri fun i => R i j k)
    simp only [tri] at *;omega
  have := f 0; have := f 1; have := f 2
  rw [←flows L u v w m q]
  simp only [row,tri] at *;omega

theorem cover (h : wide L u) (p : wide L v) (q : wide L w) (a : sheet L u v w m R)
    (z : ∀ i j k, R i j k % 2 = 0) (i : I) :
    9 ≤ lines R + 4*layer L u m i := by
  have r := offer h q a z i
  have := r 0;have := r 1;have := r 2
  have y := layers L u v m p i
  simp only [lines,tri] at y ⊢;omega

theorem oneDirection (h : wide L u) (p : wide L v) (q : wide L w)
    (a : sheet L u v w m R) (z : ∀ i j k, R i j k % 2 = 0) :
    3 ≤ lines R ∧ (marked L m ≤ 5 → 5 ≤ lines R) ∧
    (marked L m ≤ 2 → 9 ≤ lines R) ∧
    (marked L m ≤ 3 → lines R < 9 → 9 ≤ lines (EmberPattern.flip R)) := by
  have r := planeLow h q a
  have g := cover h p q a z
  have t := totalLayer L u m h
  have e : 3 ≤ lines R := by
    have := r 0; have := r 1; have := r 2;unfold lines tri;omega
  have f : (marked L m ≤ 5 → 5 ≤ lines R) ∧ (marked L m ≤ 2 → 9 ≤ lines R) := by
    have := g 0;have := g 1;have := g 2;unfold tri at t;omega
  refine ⟨e,f.1,f.2,fun s l => ?_⟩
  obtain ⟨j,b⟩ : ∃ j, row R j < 3 := by
    by_cases x : row R 0 < 3
    · exact ⟨0,x⟩
    by_cases y : row R 1 < 3
    · exact ⟨1,y⟩
    unfold lines tri at l;exact ⟨2,by omega⟩
  have := offer h q a z 0 j;have := offer h q a z 1 j;have := offer h q a z 2 j
  have := cover p h q (swapSheet a) (fun i j k => z j i k) j
  have y := byCol L u v m h j
  simp only [tri] at y;omega

theorem twoDirections (h : wide L u) (p : wide L v) (q : wide L w)
    (a : sheet L u v w m R) (z : ∀ i j k, R i j k % 2 = 0) :
    18 ≤ 2*marked L m + (lines R + lines (EmberPattern.flip R)) := by
  have b := oneDirection h p q a z
  have c := oneDirection p h q (swapSheet a) (fun i j k => z j i k)
  omega

private theorem tiny (f : I → Nat) (h : tri f = 0) (i : I) : f i = 0 := by
  unfold tri at h
  rcases (show i=0 ∨ i=1 ∨ i=2 by revert i;decide) with rfl|rfl|rfl <;> omega

theorem localPrice (h : wide L u) (p : wide L v) (q : wide L w)
    (a : sheet L u v w m R) : 18 ≤ 2*marked L m + price2 R := by
  have r : (∀ i j k, R i j k % 2 = 0) ↔ odds R = 0 := by
    constructor
    · intro z;simp [odds,cube,tri,z]
    intro z i j k
    unfold odds cube at z
    have e := tiny _ z i
    have f := tiny _ e j
    exact tiny _ f k
  unfold price2;split
  next e => exact twoDirections h p q a (r.mpr e)
  next e =>
    obtain ⟨i,j,k,y⟩ : ∃ i j k, R i j k % 2 = 1 := by
      apply Classical.byContradiction;intro n
      exact e (r.mp (fun i j k => by have h : R i j k % 2 ≠ 1 := fun b => n ⟨i,j,k,b⟩;omega))
    have b (i j k) : arr L u v w m i j k % 2 = R i j k % 2 := by have := a i j k;omega
    have g := (b i j k).trans y
    obtain ⟨l,v,s⟩ := evenLines (m:=m) h p q
    have t := minimum _ l v s i j k g
    simp only [b] at t
    have := occupied g
    unfold odds;omega
end Ternary.Flare
