import Ternary.PrismLowBridge

/-! When the four-end is solvent the five-end need not pay the linked premium. -/
namespace Ternary.PrismLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

variable {i : Fin d}

private theorem part (i : Fin d) (f : Window d → Nat) (x : Window d) (u : Cut) :
    f (put x i u) ≤ allAt i f x := by
  simp only [allAt,sum4,sum3]
  rcases u with _|a
  · omega
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega

def SoundLinks (L : List (Box d)) (x : Window d) :=
  ∀ i, Bridge L i x → Linked L i x →
    ∃ u, crowd L (put x i u) = 4 ∧ Junction.bill L (put x i u) ≠ 0

def Lone (L : List (Box d)) (x : Window d) :=
  ∃ i u, Bridge L i x ∧ crowd L (put x i u) = 4 ∧
    count L (put x i u) = 2 ∧ Front.degree L (put x i u) = 1

theorem linked_cash (n : count L x = 2) (t : crowd L x = 5) (s : SoundLinks L x) :
    3*ties L x ≤ cash L x := by
  unfold cash Cascade.Adapt.load receiver
  simp only [n,show (2:Nat)≠0 by decide,ite_false,t,ite_true,Nat.mul_one]
  unfold Junction.ties;rw [←sumI_mul]
  apply sumI_mono;intro i
  split
  · rename_i b
    obtain ⟨u,q,e⟩ := s i b.1 b.2
    have a := (sameLine _ _ _ u).mpr b.1
    refine Nat.le_trans ?_ (part i _ _ u)
    rw [ticket,ite_eq_left a,Nat.mul_one]
    exact price_three q e a
  simp

theorem lone_cash (n : count L x = 2) (t : crowd L x = 5) (s : Lone L x) :
    6 ≤ cash L x := by
  obtain ⟨i,u,b,q,p,a⟩ := s
  have m := (sameLine _ _ _ u).mpr b
  unfold cash Cascade.Adapt.load receiver
  simp only [n,show (2:Nat)≠0 by decide,ite_false,t,ite_true,Nat.mul_one]
  refine Nat.le_trans ?_ (sumI_ge _ i)
  refine Nat.le_trans ?_ (part i _ _ u)
  rw [ticket,ite_eq_left m]
  exact price_six p q m a

/-- Only unresolved premiums above twelve, excluding expensive sources. -/
noncomputable def exception (L : List (Box d)) (x : Window d) :=
  if 12 < Junction.bill L x ∧ Junction.bill L x ≤ 18 then
    (if 4 ≤ Junction.rigid L x then 6 else min 6 (3*ties L x)) - cash L x
  else 0

theorem exception_cap (L : List (Box d)) (x : Window d) :
    exception L x + 6*large L x ≤ 6*charged L x := by
  unfold exception Junction.large Junction.charged
  (repeat' split) <;> omega

theorem above (e : 12 < Junction.bill L x) :
    count L x = 2 ∧ crowd L x = 5 := by
  have n : Junction.bill L x ≠ 0 := by omega
  have b := branches n
  have c : crowd L x ≠ 4 := by intro t;have := four_room t n;omega
  exact ⟨b.1.1,by have := b.2;omega⟩

theorem waived (s : Lone L x ∨ Junction.rigid L x < 4 ∧ SoundLinks L x) :
    exception L x = 0 := by
  unfold exception;split
  · rename_i e
    obtain ⟨n,t⟩ := above e.1
    rcases s with u|⟨u,v⟩
    · have := lone_cash n t u;split <;> omega
    have := linked_cash n t v;split <;> omega
  rfl

theorem transfer (e : Junction.bill L x ≤ 18) :
    Junction.bill L x + debit L x ≤
      slack L x + cash L x + 12*charged L x + exception L x := by
  have a := debit_cap L x
  unfold pot at a
  split at a
  · rename_i q
    have b : Junction.bill L x ≤ 12*charged L x := by
      unfold Junction.charged;split
      · omega
      rename_i m;have := four_room q.2 m;omega
    omega
  by_cases n : Junction.bill L x = 0
  · omega
  have b : charged L x = 1 := ite_eq_right n
  by_cases r : 12 < Junction.bill L x
  case neg => omega
  have t := (above r).2
  have := (branches n).2
  have := limited L x
  unfold exception;rw [ite_eq_left (And.intro r e)]
  split <;> omega

theorem low_removed (s : Lone L x)
    (m : Junction.bill L x ≤ 6) (t : crowd L x = 5) :
    Junction.bill L x + debit L x ≤ slack L x + cash L x := by
  have a := debit_cap L x
  simp [pot,t] at a
  by_cases q : Junction.bill L x = 0
  · omega
  have := lone_cash (branches q).1.1 t s
  omega

end Ternary.PrismLow
