import Ternary.DawnDimGrowth

/-! A rank-two plane is the only possible one-unit increase.
Keep two binary coefficients as ordinary natural numbers mod 2. -/
namespace Ternary.DawnDim
open Lower Chart
open scoped Classical
set_option maxHeartbeats 1500000

variable {α β : Type} {L I : List α} {F : α → β → Nat}

def OnLine (s t u : Side) :=
  u = s ∨ u = t ∨ ∀ i, (s.hit i + t.hit i)%2 = u.hit i

def Wide (L : List α) (s : α → Side) := ∀ a ∈ L, ∀ b ∈ L, s a ≠ s b →
  ∃ c ∈ L, ¬OnLine (s a) (s b) (s c)

private theorem bit (s : Side) (i : Fin 3) : s.hit i ≤ 1 := by
  cases s <;> simp [Side.hit] <;> grind

private theorem ext (s t : Side) (h : ∀ i, s.hit i = t.hit i) : s = t := by
  cases s with
  | one a | omitOne a =>
    cases t with
    | one b | omitOne b => revert h b a;decide

theorem carry {a b c : Side} {p q : Nat} (ne : a ≠ b)
    (h : ∀ i, (a.hit i + p*b.hit i)%2 = q*c.hit i%2) :
    c = a ∨ ∀ i, (a.hit i + b.hit i)%2 = c.hit i := by
  have e (i) := liftMod (show p%2 = (p%2)%2 by omega) (b.hit i)
  have f (i) := liftMod (show q%2 = (q%2)%2 by omega) (c.hit i)
  have t : q%2=1 := by
    apply Classical.byContradiction;intro n
    have qz : q%2=0 := by omega
    rcases (show p%2=0 ∨ p%2=1 by omega) with g|g
    · obtain ⟨i,y⟩ := sideSome a
      have w := h i;have u := e i;have v := f i
      rw [qz,Nat.zero_mul] at v
      rw [g,Nat.zero_mul] at u
      omega
    apply ne;apply ext;intro i
    have w := h i;have u := e i;have v := f i
    rw [qz,Nat.zero_mul] at v
    rw [g,Nat.one_mul] at u
    have := bit a i;have := bit b i;omega
  rcases (show p%2=0 ∨ p%2=1 by omega) with g|g
  · left;apply ext;intro i
    have w := h i;have u := e i;have v := f i
    rw [t,Nat.one_mul] at v
    rw [g,Nat.zero_mul] at u
    have := bit a i;have := bit c i;omega
  right;intro i
  have w := h i;have u := e i;have v := f i
  rw [t,Nat.one_mul] at v
  rw [g,Nat.one_mul] at u
  have := bit c i;omega

theorem propagates {a b c d : Side} {p q : Nat}
    (h : ∀ i, (p*a.hit i + d.hit i)%2 = q*c.hit i%2)
    (e : p%2=1 → c = a ∨ ∀ i, (a.hit i + b.hit i)%2 = c.hit i) :
    OnLine a b c ↔ OnLine a b d := by
  by_cases z : p%2=0
  · have g (i) : d.hit i % 2 = q*c.hit i%2 := by
      have := liftMod (b:=0) z (a.hit i);have := h i;omega
    have f : q%2=1 := by
      obtain ⟨i,y⟩ := sideSome d
      have := g i
      have := liftMod (show q%2=(q%2)%2 by omega) (c.hit i)
      rcases (show q%2=0 ∨ q%2=1 by omega) with t|t
      · rw [t,Nat.zero_mul] at this;omega
      exact t
    have eq : d = c := by
      apply ext;intro i
      have := g i
      have u := liftMod (b:=1) f (c.hit i)
      rw [Nat.one_mul] at u
      have := bit c i;have := bit d i;omega
    rw [eq]
  have y : p%2=1 := by omega
  have u : OnLine a b c := (e y).elim Or.inl (fun f => .inr (.inr f))
  suffices OnLine a b d by exact iff_of_true u this
  by_cases h₁ : a = d
  · exact .inl h₁.symm
  have k (i) : (a.hit i + 1*d.hit i)%2 = q*c.hit i%2 := by
    have f := liftMod (b:=1) y (a.hit i);rw [Nat.one_mul] at f
    have := h i;rw [Nat.one_mul];omega
  rcases carry h₁ k with t|t
  · subst c
    obtain ⟨i,hi⟩ := sideSome d
    have := k i;rw [hi,Nat.one_mul] at this
    rcases (show a.hit i=0 ∨ a.hit i=1 by have := bit a i;omega) with y|y
    · rw [y,Nat.mul_zero] at this;omega
    have g : q%2=0 := by rw [y,Nat.mul_one] at this;omega
    exfalso;apply h₁;apply ext;intro j
    have f := liftMod (b:=0) g (a.hit j)
    have v := k j;rw [Nat.one_mul] at v
    have := bit a j;have := bit d j;omega
  rcases e y with v|v
  · obtain ⟨i,w⟩ := sideSome d
    have := t i;rw [v] at this
    have := bit a i;omega
  right;left;apply ext;intro i
  have := t i;have := v i
  have := bit d i;have := bit b i;omega

theorem coefficients (k : Indep I F) (s : α → Side) (q : α → α → Nat)
    (w : ∀ c ∈ L, ∀ x, comb I F (q c) x % 2 = F c x % 2)
    {a c : α} (ma : a ∈ L) (mc : c ∈ L) {p : α → Nat}
    (e : ∀ x, comb (a::I) (join s F) p x % 2 = join s F c x % 2)
    {b : α} (m : b ∈ I) (i : Fin 3) :
    (p a*q a b*(s a).hit i + p b*(s b).hit i)%2 = q c b*(s c).hit i%2 := by
  let u (r : α) := p a*q a r*(s a).hit i + p r*(s r).hit i + q c r*(s c).hit i
  have f (x : β) : comb I F u x % 2 = 0 := by
    have g : comb I F u x =
        (p a*(s a).hit i)*comb I F (q a) x +
        comb I (join s F) p (i,x) + (s c).hit i*comb I F (q c) x := by
      unfold comb u
      rw [←total_scale,←total_scale,←total_plus,←total_plus]
      congr 1;funext r;simp only [join];grind
    have y := liftMod (w a ma x) (p a*(s a).hit i)
    have z := liftMod (w c mc x) ((s c).hit i)
    rw [Nat.mul_comm,Nat.mul_comm (F a x),Nat.mul_assoc (p a) ((s a).hit i) (F a x)] at y
    rw [Nat.mul_comm,Nat.mul_comm (F c x)] at z
    have t := e (i,x)
    have v : comb (a::I) (join s F) p (i,x) =
        p a*((s a).hit i*F a x)+comb I (join s F) p (i,x) := total_cons _ _ _
    rw [v] at t
    change _ = (s c).hit i*F c x%2 at t
    rw [g];omega
  have := k u f b m
  unfold u at this;omega

end Ternary.DawnDim
