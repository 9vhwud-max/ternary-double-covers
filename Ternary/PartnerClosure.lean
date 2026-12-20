import Ternary.MixedFiberLift
import Ternary.PartnerMixed
import Ternary.PartnerExtra

/-! A projected submask agreeing on P forces the entire productive
island: the discarded list cannot change the triangle closure. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode

def Residual (X : Window 5 → Nat) : Prop :=
  ∀ j x u, 2*(X (put x j u) - count B (put x j u)) ≤ allAt j (fun y => X y - count B y) x

def Agrees (X : Window 5 → Nat) : Prop :=
  ∀ x, mask P x = 1 → X x = count B x

private theorem onPositive {X : Window 5 → Nat} (A : Agrees X) (x : Window 5) (a : count B x ≠ 0) :
    X x = count B x := by
  apply A
  rw [count_eq,fast] at a
  have b : mask P x ≤ 1 := by unfold mask; cases P x <;> decide
  omega

private theorem above {X : Window 5 → Nat} (A : Agrees X) (x : Window 5) : count B x ≤ X x := by
  by_cases e : count B x = 0
  · omega
  exact Nat.le_of_eq (onPositive A x e).symm

private theorem tightLine {X : Window 5 → Nat} (A : Agrees X) (D : Residual X)
    (x : Window 5) (j : Fin 5) (u : Cut) (z : count B (put x j u) = 0)
    (w : allAt j (count B) x = 6 ∨ (X (put x j u) = 0 ∧ 4 ≤ allAt j (count B) x)) :
    X (put x j u) = 0 ∧ allAt j X x = allAt j (count B) x := by
  obtain ⟨a,b,c,ab,bc,e⟩ := arrange (fun v => count B (put x j v)) u
  have t := zero_or_two (put x j a)
  have r := zero_or_two (put x j b)
  have s := zero_or_two (put x j c)
  have p := D j x u
  have q := D j x a
  unfold allAt at w p q ⊢
  rw [←e] at w p q
  rw [←e,←e]
  simp only at w p q ⊢
  have y := onPositive A (put x j b) (by omega)
  have v := onPositive A (put x j c) (by omega)
  have l := above A (put x j a)
  by_cases a0 : count B (put x j a) = 0
  · omega
  have := onPositive A (put x j a) a0
  omega

theorem agreement {X : Window 5 → Nat} (A : Agrees X) (D : Residual X) (x : Window 5)
    (hx : mask U x = 1) : X x = count B x := by
  by_cases z : count B x = 0
  · obtain ⟨j,p⟩ := (exactMask x).mp hx
    have t := (tightLine A D x j (axis x j) (by rw [put_back,z]) (.inl p)).1
    rw [put_back] at t
    exact t.trans z.symm
  exact onPositive A x z

private theorem through {X : Window 5 → Nat} (A : Agrees X) (D : Residual X)
    (Z : ∀ i x, allAt i X x % 4 = 2 → allAt i (fun y => if X y = 0 then 1 else 0) x ≤ 1)
    (x : Window 5) (hx : mask U x = 1) (j : Fin 5) (u : Cut) (z : X (put x j u) = 0)
    (g : allAt j X x % 4 = 2) : allAt j (count B) x = 6 := by
  rcases zero_or_two x with e|e
  · exact (exactField X (agreement A D) D Z x hx e j).mp g
  have l := doubled B j x (axis x j)
  rw [put_back,e] at l
  have z' : count B (put x j u) = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (above A _) (by omega))
  have eq := (tightLine A D x j u z' (.inr ⟨z,l⟩)).2
  obtain ⟨a,b,c,_,_,ord⟩ := arrange (fun _ => 0) u
  have := zero_or_two (put x j a)
  have := zero_or_two (put x j b)
  have := zero_or_two (put x j c)
  rw [eq] at g
  unfold allAt at g l ⊢
  rw [←ord] at g l ⊢
  omega

variable {d : Nat} {L : List (Box d)} {a : Window d} {K : Window d → Nat} {i : Fin d}

private theorem inject {q : Section (component L i) a 5} (cap : sumI (component L i) = 5)
    {x y} (eq : q.lift x = q.lift y) : x=y := by
  have t (j : Fin 5) : axis x j = axis y j := by
    obtain ⟨k,_,m⟩ := lifts q cap j
    rw [←m.axisEq,←m.axisEq,eq]
  rcases x with ⟨x0,x1,x2,x3,x4,⟨⟩⟩
  rcases y with ⟨y0,y1,y2,y3,y4,⟨⟩⟩
  have h0 : x0=y0 := t 0
  have h1 : x1=y1 := t 1
  have h2 : x2=y2 := t 2
  have h3 : x3=y3 := t 3
  have h4 : x4=y4 := t 4
  rw [h0,h1,h2,h3,h4]

private theorem coversU (h : Double L) (S : Island L K a i) (cap : sumI (component L i) = 5)
    (q : Section (component L i) a 5) (A : Agrees (fun x => count L (q.lift x)))
    (D : Residual (fun x => count L (q.lift x)))
    (Psub : ∀ x, mask P x = 1 → K (q.lift x) = 1) (x) (hx : mask U x = 1) :
    K (q.lift x) = 1 := by
  have pos (y) (p : count B y ≠ 0) : K (q.lift y) = 1 := by
    apply Psub
    rw [count_eq,fast] at p
    have : mask P y ≤ 1 := by unfold mask; cases P y <;> decide
    omega
  by_cases z : count B x = 0
  · obtain ⟨j,t⟩ := (exactMask x).mp hx
    obtain ⟨k,r,m⟩ := lifts q cap j
    obtain ⟨u,p⟩ : ∃ u, count B (put x j u) ≠ 0 := by
      apply Classical.byContradiction; intro no
      have zero (u) : count B (put x j u) = 0 := Classical.byContradiction fun ne => no ⟨u,ne⟩
      simp [allAt,sum4,sum3,zero] at t
    have eq := triangleSix _ (agreement A D) x j t
    rw [m.transfer] at eq
    have mod := Corner.line_mod h (q.lift x) k
    have marked : serves L k (q.lift (put x j u)) := by
      refine ⟨⟨?_,fun j h' => ?_⟩,axis x j,?_⟩
      · rw [m _ _,field_self]; omega
      · rw [r]; exact rank_first S _ (pos _ p) j h'
      rw [←m _ _,put_twice,put_back]
      exact (agreement A D x hx).trans z
    have cl := S.closed _ _ marked (axis x j)
    rw [←m _ _,put_twice,put_back,pos _ p] at cl
    exact cl
  exact pos _ z

theorem walk_invariant_on (h : Double L) (S : Island L K a i) (cap : sumI (component L i) = 5)
    (q : Section (component L i) a 5) (A : Agrees (fun x => count L (q.lift x)))
    (D : Residual (fun x => count L (q.lift x)))
    (F : Window 5 → Prop) (sub : ∀ x, F x → mask U x = 1)
    (cl : ∀ x j u, F x → allAt j (count B) x = 6 → F (put x j u))
    (w : Window d) (path : Walk L a w) :
    (∃ x, F x ∧ q.lift x = w) ↔ (∃ x, F x ∧ q.lift x = a) := by
  let X := fun x => count L (q.lift x)
  have Z (j x) (e : allAt j X x % 4 = 2) :
      allAt j (fun y => if X y = 0 then 1 else 0) x ≤ 1 := by
    obtain ⟨k,_,m⟩ := lifts q cap j
    unfold X at e
    rw [m.transfer,Corner.line_mod h] at e
    rw [show (fun y => if X y = 0 then 1 else 0) = (fun y => emptyAt L (q.lift y)) from rfl,
      m.transfer]
    exact odd_unique h _ _ (by omega)
  let inU := fun w => ∃ x, F x ∧ q.lift x = w
  have close (w : Window d) (k : Fin d) (e : rank L k = rank L i)
      (s : serves L k w) (u) (m : inU w) : inU (put w k u) := by
    obtain ⟨x,hx,rfl⟩ := m
    obtain ⟨j,em⟩ := q.move k ((component_iff k).mpr e)
    have v : Matches q k j := em
    obtain ⟨t,z⟩ := s.2
    have off : X (put x j t) = 0 := by unfold X; rw [em,z]
    have odd : allAt j X x % 4 = 2 := by
      unfold X; rw [v.transfer,Corner.line_mod h,s.1.1]
    have six := through A D Z x (sub x hx) j t off odd
    exact ⟨_,cl x j u hx six,em _ _⟩
  change inU w ↔ inU a
  induction path with
  | here => rfl
  | @step v k p s u ih =>
    have r := (fixed_outside S.direction p).2 k s
    constructor
    · intro hx
      have back := close _ k r (keep s u) (axis v k) hx
      rw [put_twice,put_back] at back
      exact ih.mp back
    exact fun hx => close _ k r s u (ih.mpr hx)

theorem forcedU (h : Double L) (S : Island L K a i) (cap : sumI (component L i) = 5)
    (q : Section (component L i) a 5) (A : Agrees (fun x => count L (q.lift x)))
    (D : Residual (fun x => count L (q.lift x)))
    (Psub : ∀ x, mask P x = 1 → K (q.lift x) = 1) (x) :
    K (q.lift x) = mask U x := by
  have f := coversU h S cap q A D Psub
  have g := walk_invariant_on h S cap q A D (fun x => mask U x = 1)
    (fun _ e => e) (fun x j u _ six => ((wholeLine x j).mpr six).1 u)
  let p : Window 5 := (some 0,some 0,some 0,some 0,some 1,())
  have hp : mask U p = 1 := by decide +revert
  have root := (g _ (S.connected _ (by rw [f p hp]; decide))).mp ⟨p,hp,rfl⟩
  by_cases m : K (q.lift x) = 0
  · have : mask U x ≤ 1 := by unfold mask; cases U x <;> decide
    have := f x
    omega
  obtain ⟨y,u,e⟩ := (g _ (S.connected _ m)).mpr root
  rw [←inject cap e,u,f y u]

end Ternary.Active.Refine.Foot.Mixed
