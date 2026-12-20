import Ternary.FiberPairWeight

/-! Arithmetic reduction to three sorted omission frequencies and their slices. -/
namespace Ternary.FiberPair
open Lower Chart
set_option maxHeartbeats 500000
variable {I : Ax} {L : Fam} {i : Nat} {d : Nat}

def Good0 (n T : Nat) := (n = 0 ∨ n = 2) ∧ T = 0
def Good1 (n T : Nat) := ((n = 0 ∨ n = 2) ∧ T = 0) ∨ (n = 3 ∧ T = 1)
def Good2 (n T : Nat) := (n = 0 ∧ T = 0) ∨ (2 ≤ n ∧ n ≤ 4 ∧ T+4=2*n)
def Good3 (n T : Nat) := (n = 0 ∧ T = 0) ∨ (2 ≤ n ∧ n ≤ 5 ∧ T+8=4*n) ∨ (n=6 ∧ T=18)
def Good4 (n T : Nat) := ((n = 0 ∨ n = 2) ∧ T = 0) ∨ (n = 3 ∧ T = 8) ∨ (n = 4 ∧ T = 16) ∨
    (n = 5 ∧ T = 24) ∨ (n = 6 ∧ (T = 32 ∨ T = 36)) ∨ (n = 7 ∧ T = 44) ∨
    (n = 8 ∧ T = 56) ∨ (n = 9 ∧ T = 72)

def Classifies (d : Nat) (P : Nat → Nat → Prop) :=
    ∀ {I : Ax} {L : Fam}, Valid I L → I.Nodup → I.length = d → P L.length (full I L)

theorem class0 : Classifies 0 Good0 := by
  intro I L h _ e
  have hi : I = [] := by simpa using e
  subst I
  have eq := h (fun _ => 0)
  simp only [freq,hitOn,total_const,Nat.one_mul] at eq
  exact ⟨eq,rfl⟩

structure Row (P : Nat → Nat → Prop) (p n T t x y z : Nat) : Prop where
  hxy : x ≤ y
  hyz : y ≤ z
  sum : x+y+z = n
  cap : (x=0 ∧ t=0) ∨ (x=1 ∧ t=p) ∨ (x=2 ∧ t+2≤2*p) ∨ (x=3 ∧ t+6≤3*p) ∨ 4≤x
  vals : ∃ a b c, P (y+z) a ∧ P (x+z) b ∧ P (x+y) c ∧ T=t+a+b+c

theorem order3 (f : Fin 3 → Nat) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ f u ≤ f v ∧ f v ≤ f w := by
  have a : 0 ≠ (1 : Fin 3) := by decide
  have b : 0 ≠ (2 : Fin 3) := by decide
  have c : 1 ≠ (2 : Fin 3) := by decide
  by_cases h : f 0 ≤ f 1
  · by_cases k : f 1 ≤ f 2
    · exact ⟨0,1,2,a,b,c,h,k⟩
    by_cases j : f 0 ≤ f 2
    · exact ⟨0,2,1,b,a,c.symm,j,by omega⟩
    exact ⟨2,0,1,b.symm,c.symm,a,by omega,h⟩
  by_cases k : f 0 ≤ f 2
  · exact ⟨1,0,2,a.symm,c,b,by omega,k⟩
  by_cases j : f 1 ≤ f 2
  · exact ⟨1,2,0,c,a.symm,b.symm,j,by omega⟩
  exact ⟨2,1,0,c.symm,b.symm,a.symm,by omega,by omega⟩

theorem sum_order {u v w : Fin 3} (hu : u ≠ v) (hv : u ≠ w) (hw : v ≠ w)
    (f : Fin 3 → Nat) : sum3 f = f u + f v + f w := by
  have cases3 (t : Fin 3) : t=0 ∨ t=1 ∨ t=2 := by omega
  unfold sum3
  rcases cases3 u with rfl|rfl|rfl <;> rcases cases3 v with rfl|rfl|rfl <;>
    rcases cases3 w with rfl|rfl|rfl <;> omega

theorem getRow {P : Nat → Nat → Prop} (prev : Classifies d P) (h : Valid I L)
    (hd : I.Nodup) (he : I.length = d+1) (hi : i ∈ I) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      Row P (2^d) L.length (full I L) (line I L i) (size L i u) (size L i v) (size L i w) := by
  obtain ⟨u,v,w,hu,hv,hw,hy,hz⟩ := order3 (size L i)
  have es := len3 L i
  rw [sum_order hu hv hw] at es
  refine ⟨u,v,w,hu,hv,hw,hy,hz,es,?_,?_⟩
  · have cap := line_cap h hd hi u
    rw [he,Nat.add_sub_cancel] at cap
    rcases (show size L i u = 0 ∨ size L i u = 1 ∨ size L i u = 2 ∨ size L i u = 3 ∨ 4 ≤ size L i u by omega) with eq|eq|eq|eq|eq
    · left; exact ⟨eq, by rw [eq] at cap; simp at cap; omega⟩
    · exact .inr (.inl ⟨eq,cap.2 eq⟩)
    · exact .inr (.inr (.inl ⟨eq,by rw [eq] at cap; rw [Nat.mul_comm (2^d)] at cap; omega⟩))
    · exact .inr (.inr (.inr (.inl ⟨eq,by rw [eq] at cap; rw [Nat.mul_comm (2^d)] at cap; omega⟩)))
    exact .inr (.inr (.inr (.inr eq)))
  have val (k) := prev (h.slice hd hi k) (hd.erase _) (by rw [List.length_erase_of_mem hi,he]; rfl)
  have a := val u; have b := val v; have c := val w
  have := len_cut L i u; have := len_cut L i v; have := len_cut L i w
  rw [show (cut L i u).length = size L i v + size L i w by omega] at a
  rw [show (cut L i v).length = size L i u + size L i w by omega] at b
  rw [show (cut L i w).length = size L i u + size L i v by omega] at c
  refine ⟨_,_,_,a,b,c,?_⟩
  rw [full_slice L hd hi,sum_order hu hv hw]
  omega

theorem between (f : Nat → Nat) (he : I.length = d) (hp : 0 < d) :
    (∃ i ∈ I, d*f i ≤ total I f) ∧ (∃ j ∈ I, total I f ≤ d*f j) := by
  constructor
  · apply Classical.byContradiction; intro h
    have e (i) (hi : i ∈ I) : total I f + 1 ≤ d*f i := by
      exact Nat.lt_of_not_le (fun hc => h ⟨i, hi, hc⟩)
    have ht := total_le I (fun _ => total I f+1) (fun i => d*f i) e
    rw [total_const,total_scale,he,Nat.add_mul,Nat.one_mul,Nat.mul_comm (total I f)] at ht
    omega
  · apply Classical.byContradiction; intro h
    have e (i) (hi : i ∈ I) : d*f i + 1 ≤ total I f := by
      exact Nat.lt_of_not_le (fun hc => h ⟨i, hi, hc⟩)
    have ht := total_le I (fun i => d*f i+1) (fun _ => total I f) e
    simp only [total_plus,total_scale,total_const,he,Nat.one_mul,Nat.mul_comm (total I f)] at ht
    omega

variable {n T t x y z : Nat}

private theorem step1 (r : Row Good0 1 n T t x y z) (_e : T ≤ 1*t) :
    Good1 n T := by
  obtain ⟨_,_,_,cap,a,b,c,h₁,h₂,h₃,_⟩ := r
  unfold Good0 at h₁ h₂ h₃
  unfold Good1
  rcases cap with h|h|h|h|h <;> omega

theorem class1 : Classifies 1 Good1 := by
  intro I L h hd he
  obtain ⟨_,⟨j,hj,ej⟩⟩ := between (line I L) he (by decide)
  obtain ⟨_,_,_,_,_,_,rj⟩ := getRow class0 h hd he hj
  exact step1 rj ej

private theorem step2 (r : Row Good1 2 n T t x y z) (e : T ≤ 2*t) :
    Good2 n T := by
  obtain ⟨_,_,_,cap,a,b,c,h₁,h₂,h₃,_⟩ := r
  unfold Good1 at h₁ h₂ h₃
  unfold Good2
  rcases cap with h|h|h|h|h <;> omega

theorem class2 : Classifies 2 Good2 := by
  intro I L h hd he
  obtain ⟨_,⟨j,hj,ej⟩⟩ := between (line I L) he (by decide)
  obtain ⟨_,_,_,_,_,_,rj⟩ := getRow class1 h hd he hj
  exact step2 rj ej

private theorem step3 (r : Row Good2 4 n T t x y z) (e : T ≤ 3*t) :
    Good3 n T := by
  obtain ⟨_,_,_,cap,a,b,c,h₁,h₂,h₃,_⟩ := r
  unfold Good2 at h₁ h₂ h₃
  unfold Good3
  rcases cap with h|h|h|h|h <;> omega

theorem class3 : Classifies 3 Good3 := by
  intro I L h hd he
  obtain ⟨_,⟨j,hj,ej⟩⟩ := between (line I L) he (by decide)
  obtain ⟨_,_,_,_,_,_,rj⟩ := getRow class2 h hd he hj
  exact step3 rj ej


theorem row4 {n T t x y z : Nat} (r : Row Good3 8 n T t x y z) :
    (n ≤ 5 → T ≤ 4*t → (n = 0 ∧ T = 0) ∨ (2 ≤ n ∧ T+16=8*n)) ∧
    (n=6 → (T ≤ 32 → T ≤ 4*t → T=32) ∧ (T > 32 → T ≥ 4*t → T=36)) ∧
    (n=7 → T > 42 → T ≥ 4*t → T=44) ∧
    (n=7 → T ≤ 42 → T > 4*t) ∧
    (n=8 → T ≤ 4*t → T=56) ∧
    (n=9 → T ≤ 4*t → T=72) ∧ n ≤ 9 := by
  obtain ⟨_,_,_,cap,a,b,c,h₁,h₂,h₃,_⟩ := r
  unfold Good3 at h₁ h₂ h₃
  rcases cap with h|h|h|h|h <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem class4 : Classifies 4 Good4 := by
  intro I L h hd he
  obtain ⟨⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := between (line I L) he (by decide)
  obtain ⟨_,_,_,_,_,_,rj⟩ := getRow class3 h hd he hj
  obtain ⟨_,_,_,_,_,_,ri⟩ := getRow class3 h hd he hi
  change 4 * line I L i ≤ full I L at ei
  change full I L ≤ 4 * line I L j at ej
  obtain ⟨_,si,li,_,_,_,_⟩ := row4 ri
  obtain ⟨a,b,_,c,d,e,g⟩ := row4 rj
  rcases (show L.length ≤ 5 ∨ L.length = 6 ∨ L.length = 7 ∨ L.length = 8 ∨ L.length = 9 by omega) with p|p|p|p|p
  · have := a p ej; unfold Good4; clear b c d e li si; omega
  · right; right; right; right; left; exact ⟨p,by have := si p; have := b p; omega⟩
  · right; right; right; right; right; left; exact ⟨p,li p (by have := c p; omega) ei⟩
  · right; right; right; right; right; right; left; exact ⟨p,d p ej⟩
  · right; right; right; right; right; right; right; exact ⟨p,e p ej⟩

end Ternary.FiberPair
