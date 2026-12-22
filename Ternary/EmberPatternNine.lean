import Ternary.EmberPatternArray

namespace Ternary.EmberPattern
open Lower Chart DawnMix
set_option maxHeartbeats 1700000
variable {α : Type} {L : List α} {u v w : α → Side} {m : α → Nat} {B : Array3}

def residual (A B : Array3) := ∀ i j k, (A i j k + 2*B i j k)%4 = 2

theorem oddPlane (h : wide L u) (q : wide L w)
    (a : residual (arr L u v w m) B) (j : I) : plane B j % 2 = 1 := by
  have g (k : I) :
      (tri (fun i => arr L u v w m i j k) + 2*tri (fun i => B i j k)) % 4 = 2 := by
    have := a 0 j k; have := a 1 j k; have := a 2 j k
    simp only [tri];omega
  have y := evenPlane L u v w m h q j
  have := g 0; have := g 1; have := g 2
  simp only [plane,tri] at *
  omega

theorem offered (h : wide L u) (q : wide L w) (a : residual (arr L u v w m) B)
    (i j : I) : 3 ≤ plane B j + 2*flow L u v m i j := by
  have g (k : I) : 1 ≤ tri (fun i => B i j k) + stream L u v w m i j k := by
    have e := a i j k
    have f := streamMod L u v w m h i j k
    have := a 0 j k; have := a 1 j k; have := a 2 j k
    simp only [tri] at *
    omega
  have := g 0; have := g 1; have := g 2
  rw [←flows L u v w m q]
  simp only [plane,tri] at *
  omega

theorem layerBound (h : wide L u) (p : wide L v) (q : wide L w)
    (a : residual (arr L u v w m) B) (i : I) :
    9 ≤ cube B + 4*layer L u m i := by
  have g := offered h q a i
  have := g 0;have := g 1;have := g 2
  have y := layers L u v m p i
  rw [←planes]
  unfold tri at y ⊢
  omega

private theorem reflArr : arr L v u w m = flip (arr L u v w m) := by
  funext i j k
  unfold arr flip;apply congrArg (total L);funext b;ac_rfl

/-- Nine marks, assuming even pair trace at all prefix points.
The second prefix orientation rules out three marks with only five residual units. -/
theorem evenNine (h : wide L u) (p : wide L v) (q : wide L w)
    (a : residual (arr L u v w m) B) : 9 ≤ marked L m + cube B := by
  have b := oddPlane h q a
  have i := layerBound h p q a
  have j : ∀ k, 9 ≤ cube B + 4*layer L v m k := by
    have d : residual (arr L v u w m) (flip B) := by
      rw [reflArr];exact fun x y z => a y x z
    have s := layerBound p h q d
    rw [flipped B] at s
    exact s
  have y := totalLayer L u m h
  have c := planes B
  have r := b 0;have s := b 1;have t := b 2
  unfold tri at y c
  by_cases g : 9 ≤ cube B
  · omega
  by_cases e : cube B ≤ 3
  · have := i 0;have := i 1;have := i 2;omega
  obtain ⟨z,f⟩ : ∃ z, plane B z = 1 := by
    by_cases x : plane B 0 = 1
    · exact ⟨0,x⟩
    by_cases x : plane B 1 = 1
    · exact ⟨1,x⟩
    exact ⟨2,by omega⟩
  have d := byCol L u v m h z
  have := j z
  have r := offered h q a 0 z
  have s := offered h q a 1 z
  have t := offered h q a 2 z
  simp only [tri] at d
  omega

private theorem atMostHalf (f : I → Nat) (b : ∀ i, f i ≤ 1)
    (h : tri f % 2 = 0) (i : I) : 2*f i ≤ tri f := by
  have := b 0;have := b 1;have := b 2
  unfold tri at h ⊢
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i;decide) with rfl|rfl|rfl <;> omega

theorem evenLines (h : wide L u) (p : wide L v) (q : wide L w) :
    let F := arr L u v w m
    (∀ j k, tri (fun i => F i j k)%2 = 0) ∧
    (∀ i k, tri (fun j => F i j k)%2 = 0) ∧
    (∀ i j, tri (fun k => F i j k)%2 = 0) := by
  dsimp only
  have e := evenLine L v u w m p
  rw [reflArr] at e
  have y := evenLine L w u v m q
  have r : arr L w u v m = (fun k i j => arr L u v w m i j k) := by
    funext k i j;unfold arr
    apply congrArg (total L);funext b;ac_rfl
  rw [r] at y
  exact ⟨evenLine L u v w m h,e,y⟩

/-- A nonzero binary array even on each axis-parallel line has weight at least eight. -/
theorem minimum (F : Array3)
    (e : ∀ j k, tri (fun i => F i j k)%2 = 0)
    (f : ∀ i k, tri (fun j => F i j k)%2 = 0)
    (g : ∀ i j, tri (fun k => F i j k)%2 = 0)
    (x y z : I) (w : F x y z%2 = 1) :
    8 ≤ cube (fun i j k => F i j k%2) := by
  have a (i j) := atMostHalf (fun k => F i j k%2) (fun _ => by omega)
    (by have := g i j;simp only [tri] at *;omega) z
  have b (i) := atMostHalf (fun j => F i j z%2) (fun _ => by omega)
    (by have := f i z;simp only [tri] at *;omega) y
  have c := atMostHalf (fun i => F i y z%2) (fun _ => by omega)
    (by have := e y z;simp only [tri] at *;omega) x
  have d (i) : 4*(F i y z%2) ≤ tri (fun j => tri (fun k => F i j k%2)) := by
    have := a i 0;have := a i 1;have := a i 2;have := b i
    simp only [tri] at *
    omega
  have := d 0;have := d 1;have := d 2
  simp only [cube,tri] at *
  omega

theorem occupied {i j k : I} (a : arr L u v w m i j k%2 = 1) : 1 ≤ marked L m := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    simp only [arr,marked,total_cons] at *
    by_cases e : m b%2 = 0
    · rw [Nat.add_mod,Nat.mul_mod,e,Nat.mul_zero] at a
      have := ih (by omega)
      omega
    omega

theorem localNine (h : wide L u) (p : wide L v) (q : wide L w)
    (a : ∀ i j k, (arr L u v w m i j k + arr L u v w m i j k%2 + 2*B i j k)%4 = 2) :
    9 ≤ marked L m + cube (fun i j k => arr L u v w m i j k%2) + cube B := by
  by_cases e : ∀ i j k, arr L u v w m i j k%2 = 0
  · have d : residual (arr L u v w m) B := by
      intro i j k;have := a i j k;rw [e] at this;omega
    have := evenNine h p q d;omega
  obtain ⟨i,j,k,y⟩ := (show ∃ i j k, arr L u v w m i j k%2 = 1 from by
    apply Classical.byContradiction;intro n
    exact e (fun i j k => by have m0 : arr L u v w m i j k%2 ≠ 1 := fun t => n ⟨i,j,k,t⟩;omega))
  obtain ⟨l,r,s⟩ := evenLines (m:=m) h p q
  have := minimum _ l r s i j k y
  have := occupied y
  omega

end Ternary.EmberPattern
