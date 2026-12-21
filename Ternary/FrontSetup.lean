import Ternary.Fuse

namespace Ternary.Active.Refine.Foot.Offset.Front
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

/-- Membership in the union of weak lines, without taking paths. -/
def OnWeak (L : List (Box d)) (i : Fin d) (x : Window d) :=
  ∃ u, Weak L i (put x i u)

def tariff (t : Nat) :=
  if t = 1 then 28 else if t = 2 then 18 else if t = 3 then 12 else if t = 4 then 6 else 4

noncomputable def quoteAt (L : List (Box d)) (x : Window d) :=
  if count L x = 0 then 0 else tariff (crowd L x)

/-- Only weak lines whose three base payments are insufficient. -/
def Red (L : List (Box d)) (i : Fin d) (x : Window d) :=
  OnWeak L i x ∧ allAt i (quoteAt L) x < 36

noncomputable def degree (L : List (Box d)) (x : Window d) :=
  sumI (fun i => if Red L i x then 1 else 0)

theorem fixed (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    OnWeak L i (put x i u) ↔ OnWeak L i x := by
  simp only [OnWeak,put_twice]

theorem red_fixed (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    Red L i (put x i u) ↔ Red L i x := by
  simp only [Red,fixed,allAt,put_twice]

theorem active (p : OnWeak L i x) : serves L i x := by
  obtain ⟨u,h⟩ := p
  simpa only [put_twice,put_back] using keep h.1 (axis x i)

theorem positive (h : Double L) (p : OnWeak L i x) (n : count L x ≠ 0) :
    count L x = 2 := by
  obtain ⟨u,g⟩ := p
  have m := (OuterPay.shape h g).2.1
  simp only [allAt,put_twice] at m
  have t := (on_line h i x (axis x i)).1
  have z : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  rw [put_back] at t;unfold allAt at t;omega

theorem limited (L : List (Box d)) (x : Window d) : degree L x ≤ crowd L x := by
  apply sumI_mono; intro i
  by_cases r : Red L i x
  · simp [r,vote,active r.1]
  simp [r]

theorem cool (h : Double L) (n : 2 < count L x) : degree L x = 0 := by
  have f (i) : ¬Red L i x := fun r => Nat.ne_of_gt n (positive h r.1 (by omega))
  simp [degree,f,sumI_zero]

/-- Any single-hole line with four charges decomposes into three positive
terms. The formula applies to both systems of prices. -/
theorem data (h : Double L) (w : Five L) (s : serves L i x) (z : count L x = 0) :
    ∃ p q v g : Nat,
    1 ≤ p ∧ p ≤ q ∧ q ≤ v ∧ v ≤ 5 ∧
    (crowd L x = 1 → p+q+v ≤ 11) ∧
    (crowd L x = 2 → p+q+v ≤ 12) ∧
    (g=0 ∨ 4 ≤ g) ∧
    (crowd L x = 1 → g = 0 → base p + base q + base v < 258 → OnWeak L i x) ∧
    (crowd L x = 1 → g = 0 → pattern p q v → strained L i x) ∧
    allAt i (quoteAt L) x = tariff p + tariff q + tariff v ∧
    ∀ (f : Nat → Nat) (c : Nat) (k : Nat),
      allAt i (fun y => if count L y = 0 then c else f (crowd L y) + k * surplusMark L y) x =
        c + (f p + f q + f v) + k*g := by
  obtain ⟨a,b,c,u,t,e⟩ := arrange (fun r => crowd L (put x i r)) (axis x i)
  have o := odd_unique h i x s.1.1
  rw [allAt,←e,put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at o
  have pos (y) (m : emptyAt L (put x i y) = 0) :
      count L (put x i y) ≠ 0 ∧ 2 + surplusMark L (put x i y) = count L (put x i y) := by
    have : count L (put x i y) % 4 + 2*carry L (put x i y) = 2 := carry_formula h _
    unfold emptyAt at m; unfold surplusMark; split at m <;> omega
  obtain ⟨aa,ma⟩ := pos a (by omega)
  obtain ⟨bb,mb⟩ := pos b (by omega)
  obtain ⟨cc,mc⟩ := pos c (by omega)
  have j := Refine.pressure x s z
  have y := joint_count s
  have := w i
  rw [allAt,←e,put_back] at j
  have eq := Corner.line_mod h x i
  rw [s.1.1,allAt,←e,put_back,z] at eq
  have d1 := (Refine.weight w (keep s a)).2.1
  have d5 := (Refine.weight w (keep s c)).2.2
  refine ⟨_,_,_,surplusMark L (put x i a) + surplusMark L (put x i b) +
    surplusMark L (put x i c), d1,u,t,d5,by omega,by omega,by omega,?_,?_,?_,?_⟩
  · intro one m low
    refine ⟨axis x i,?_⟩
    rw [put_back];refine ⟨s,z,?_⟩
    rw [allAt,allAt,←e,←e,put_back]
    simp only [send,ask,z,one,vote,keep s,s,aa,bb,cc,ite_true,ite_false,Nat.mul_one]
    omega
  · intro one m pat
    have r : sumI (rival L i x) = 4 := by unfold pattern at pat;omega
    refine ⟨s,z,one,r,axis x i,a,b,c,unique e,?_,?_,?_,?_,?_,pat⟩
    all_goals simp only [put_back]; omega
  · rw [allAt,←e,put_back]
    simp [quoteAt,z,aa,bb,cc]
  intro f c' k
  rw [allAt,←e,put_back]
  simp only [z,aa,bb,cc,ite_true,ite_false,Nat.mul_add]; omega

end Ternary.Active.Refine.Foot.Offset.Front
