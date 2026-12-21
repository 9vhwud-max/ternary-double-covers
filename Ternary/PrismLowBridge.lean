import Ternary.PrismLow

/-! A second transfer from the four-end of a linked or unlinked 245 line. -/
namespace Ternary.PrismLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

variable {i : Fin d}

noncomputable def ports (L : List (Box d)) (x : Window d) :=
  sumI fun i => if Bridge L i x then 1 else 0

theorem port_count (L : List (Box d)) (x : Window d) :
    ports L x + rigid L x = rich L x := by
  unfold ports Junction.rigid Front.rich;rw [←sumI_add]
  apply congrArg sumI;funext i
  by_cases b : Bridge L i x
  · simp [b,b.1]
  simp [b]

theorem four_room (q : crowd L x = 4) (e : Junction.bill L x ≠ 0) :
    Junction.bill L x + 3*ports L x ≤ 12 := by
  have := (branches e).2
  have := port_count L x
  have := limited L x
  have := subset L x
  omega

noncomputable def pot (L : List (Box d)) (x : Window d) :=
  if count L x = 2 ∧ crowd L x = 4 then
    12*charged L x + slack L x - Junction.bill L x else 0

noncomputable def price (L : List (Box d)) (x : Window d) :=
  pot L x / ports L x

theorem price_three (q : crowd L x = 4) (e : Junction.bill L x ≠ 0) (b : Bridge L i x) :
    3 ≤ price L x := by
  have u := sumI_ge (fun j => if Bridge L j x then 1 else 0) i
  have p : 0 < ports L x := by rw [ite_eq_left b] at u;exact u
  apply (Nat.le_div_iff_mul_le p).mpr
  have a := four_room q e
  have s := (branches e).1.1
  simp only [pot,s,q,true_and,ite_true,charged,ite_eq_right e];omega

theorem price_six (p : count L x = 2) (q : crowd L x = 4) (b : Bridge L i x)
    (s : degree L x = 1) : 6 ≤ price L x := by
  have u := sumI_ge (fun j => if Bridge L j x then 1 else 0) i
  have a : 0 < ports L x := by rw [ite_eq_left b] at u;exact u
  have := port_count L x
  have := subset L x
  have e : Junction.bill L x = 0 := by
    by_cases f : Junction.bill L x = 0
    · exact f
    have := (branches f).1.2.1;omega
  have := four_credit p q
  apply (Nat.le_div_iff_mul_le a).mpr
  simp only [pot,p,q,true_and,ite_true,e,Nat.sub_zero];omega

noncomputable def ticket (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Bridge L i x then price L x else 0

noncomputable def debit (L : List (Box d)) (x : Window d) :=
  sumI fun i => ticket L i x

noncomputable def receiver (L : List (Box d)) (x : Window d) :=
  if count L x = 0 then 0 else if crowd L x = 5 then 1 else 0

noncomputable def cash (L : List (Box d)) (x : Window d) :=
  Cascade.Adapt.load (ticket L) x * receiver L x

theorem debit_cap (L : List (Box d)) (x : Window d) : debit L x ≤ pot L x := by
  have f (i) : ticket L i x = price L x * (if Bridge L i x then 1 else 0) := by
    unfold ticket;split <;> simp
  unfold debit;rw [funext f,sumI_mul]
  exact Nat.div_mul_le_self _ _

private theorem one (h : Double L) (w : Five L) (b : Bridge L i x) (z : count L x = 0) :
    allAt i (receiver L) x = 1 := by
  obtain ⟨p,q,v,g,l,a,c,u,_,_,_,_,_,t,r⟩ := data h w (active b.1.1.1) z
  have y := r step 0 0
  simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at y
  change allAt i (steps L) x = _ at y
  obtain ⟨rfl,rfl,rfl⟩ := table245 l a c u (t.symm.trans b.2.1) (y.symm.trans b.2.2)
  have m := r (fun t => if t=5 then 1 else 0) 0 0
  simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at m
  exact m

theorem five_end (h : Double L) (w : Five L) (b : Bridge L i x) :
    allAt i (receiver L) x = 1 := by
  obtain ⟨u,z⟩ := (active b.1.1.1).2
  simpa only [allAt,put_twice] using one h w ((sameLine _ _ _ u).mpr b) z

theorem exchange (h : Double L) (w : Five L) :
    census 1 1 (debit L) = census 1 1 (cash L) := by
  have f (x) : debit L x = Cascade.Adapt.paid (ticket L) (receiver L) x := by
    unfold debit Cascade.Adapt.paid
    apply congrArg sumI;funext i
    by_cases b : Bridge L i x
    · rw [five_end h w b,Nat.mul_one]
    simp [ticket,b]
  rw [funext f];exact Cascade.Adapt.exchange _ _

end Ternary.PrismLow
