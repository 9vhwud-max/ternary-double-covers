import Ternary.PrismJoint

namespace Ternary.Surge
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
set_option maxHeartbeats 1000000

def Clear (L : List (Box d)) (i : Fin d) (x : Window d) :=
  ∀ j, i ≠ j → component L i j = 1 → axis x j ≠ none

noncomputable def bonus (L : List (Box d)) (x : Window d) :=
  if count L x ≠ 0 ∧ ∃ j, serves L j x ∧ axis x j = none then 1 else 0

private theorem fixedClear (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    Clear L i (put x i u) ↔ Clear L i x := by
  constructor <;> intro h j ne a <;> have t := h j ne a
  · rwa [axis_put_other _ _ _ _ ne] at t
  rwa [axis_put_other _ _ _ _ ne]

private theorem boosted (w : Five L) (g : Gold L i x) (no : ¬ Clear L i x) :
    allAt i (crowd L) x + 2 ≤ 12 + allAt i (bonus L) x := by
  obtain ⟨u,p⟩ := g.2
  let y := put x i u
  obtain ⟨j,ne,q,star⟩ : ∃ j, i ≠ j ∧ component L i j = 1 ∧ axis x j = none := by
    apply Classical.byContradiction;intro h
    exact no (fun j ne q a => h ⟨j,ne,q,a⟩)
  have r : Path L i j ∧ Path L j i := by unfold component at q;split at q <;> grind
  obtain ⟨even,yes⟩ := rivalry w p.1 ne r
  have rv : rival L i y j = 1 := ite_eq_left ⟨r.2,even,yes⟩
  have s : serves L i y := p.1.1
  have z : count L y = 0 := p.1.2.1
  have k : crowd L y = 1 := p.1.2.2.1
  have b : sumI (rival L i y) = 4 := p.1.2.2.2.1
  have cost (v) : vote L (put y i v) j ≤ bonus L (put y i v) := by
    by_cases a : serves L j (put y i v)
    · have e : axis (put y i v) j = none := by
        simp only [y,put_twice,axis_put_other _ _ _ _ ne,star]
      have f : count L (put y i v) ≠ 0 := by
        have bad : v ≠ u := by
          intro h;subst v
          simp only [y,put_twice] at a
          have m := a.1.1;omega
        have h := p.2.1
        rw [axis_put_self] at h
        cases v with
        | none => exact (bad h.symm).elim
        | some v => rw [show count L (put y i (some v)) = 2 from pos_of_pure p v];decide
      simp [vote,a,bonus,f,show ∃ k, serves L k (put y i v) ∧ axis (put y i v) k = none from ⟨j,a,e⟩]
    simp [vote,a]
  have c : allAt i (fun t => vote L t j) y ≤ allAt i (bonus L) y :=
    Nat.add_le_add (cost none)
      (Nat.add_le_add (Nat.add_le_add (cost (some 0)) (cost (some 1))) (cost (some 2)))
  have line (l) : allAt i (fun t => vote L t l) y + 2 * (if l=j then 1 else 0) ≤
      4 * vote L y l + 2 * rival L i y l + allAt i (bonus L) y * (if l=j then 1 else 0) := by
    by_cases t : l=j
    · subst l;simp only [rv,ite_true,Nat.mul_one];omega
    simpa only [t,ite_false,Nat.mul_zero,Nat.add_zero] using voice y s z l
  have a := sumI_mono line
  rw [sumI_add,sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_mul,sumI_delta,b,
    show sumI (vote L y) = 1 from k] at a
  have e : sumI (fun l => allAt i (fun t => vote L t l) y) = allAt i (crowd L) y := by
    simp only [crowd,allAt,sum4,sum3,sumI_add]
  rw [e] at a
  simp only [y,allAt,put_twice] at a ⊢
  omega

private noncomputable def tip (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Gold L i x then
    if Junction.Bridge L i x then (if crowd L x = 5 then 9 else 0)
    else if crowd L x = 4 then 15 else if crowd L x = 5 then 24 else 0
  else 0

private theorem point_cap (L : List (Box d)) (x : Window d) :
    5 * Junction.bill L x ≤ sumI (fun i => tip L i x) := by
  by_cases z : Junction.bill L x = 0
  · simp [z]
  have t := limited L x
  rcases (Junction.branches z).2 with ⟨a,_,_,b⟩ | ⟨a,_,_,b⟩
  · have o : 15 * Junction.rigid L x ≤ sumI (fun i => tip L i x) := by
      unfold Junction.rigid; rw [←sumI_mul]
      apply sumI_mono;intro j
      split
      · rename_i u;simp [tip,a,u.1,u.2]
      simp
    omega
  have k : Junction.rigid L x + Junction.ties L x ≤ Front.rich L x := by
    unfold Junction.rigid Junction.ties Front.rich;rw [←sumI_add]
    apply sumI_mono;intro i
    by_cases u : Junction.Bridge L i x
    · simp [u,u.1];split <;> decide
    simp [u]
  have o : 24 * Junction.rigid L x + 9 * Junction.ties L x ≤ sumI (fun i => tip L i x) := by
    unfold Junction.rigid Junction.ties;rw [←sumI_mul,←sumI_mul,←sumI_add]
    apply sumI_mono;intro j
    by_cases u : Junction.Bridge L j x
    · simp [tip,a,u,u.1];split <;> decide
    by_cases g : Gold L j x <;> simp [tip,a,u,g]
  have := Front.subset L x
  omega


private def rate (k : Nat) := if k=3 then 12 else if k=4 then 9 else 0

private noncomputable def take (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Gold L i x then
    (if Clear L i x then 6 else 5) * (rate (crowd L x) + 3 * bonus L x)
  else 0

private theorem line_cap (w : Five L) (i : Fin d) (x : Window d) :
    allAt i (fun y => 6 * tip L i y) x ≤ allAt i (take L i) x ∧
    allAt i (fun y => 6 * tip L i y) x ≤ 180 := by
  by_cases g : Gold L i x
  case neg =>
    have z (u) : tip L i (put x i u) = 0 := ite_eq_right (mt (gold_fixed L i x u).mp g)
    simp [allAt,sum4,sum3,z]
  have s := (step_gold g).1
  obtain ⟨u,p⟩ := g.2
  obtain ⟨m,r,t,z,nd,nm,nr,nt,nz,tm,pat⟩ := p.1.2.2.2.2
  simp only [put_twice] at nm nr nt nz tm pat
  have atStar : m = none := by
    cases m with
    | none => rfl
    | some k =>
      have := pos_of_pure p k
      rw [put_twice] at this;omega
  subst m
  have ord (f : Window d → Nat) : allAt i f x =
      f (put x i none) + f (put x i r) + f (put x i t) + f (put x i z) := by
    cases r <;> cases t <;> cases z <;> simp [List.nodup_cons] at nd
    exact reorder ⟨nd.1.1,nd.1.2,nd.2⟩ (fun u => f (put x i u))
  have bridge (l : crowd L (put x i r) = 2) (m : crowd L (put x i t) = 4)
      (n : crowd L (put x i z) = 5) : Junction.Bridge L i x := by
    refine ⟨g,?_,?_⟩ <;> rw [ord] <;>
      simp [quoteAt,Junction.steps,nm,nr,nt,nz,l,m,n,Front.tariff,step]

  have u := fun a => boosted w g a
  simp only [ord] at u
  simp only [ord]
  simp only [tip,take,gold_fixed,Junction.sameLine,g,ite_true,fixedClear,tm]
  rcases pat with ⟨l,m,n⟩ | ⟨l,m,n⟩ | ⟨l,m,n⟩ | ⟨l,m,n⟩
  · simp only [l,m,n] at u ⊢
    by_cases a : Clear L i x <;> by_cases k : Junction.Bridge L i x <;>
      simp [rate,a,k] <;> omega
  · simp only [l,m,n] at u ⊢
    by_cases a : Clear L i x <;> by_cases k : Junction.Bridge L i x <;>
      simp [rate,a,k] <;> try have := u a
    all_goals omega
  · simp only [l,m,n] at u ⊢
    by_cases a : Clear L i x <;> by_cases k : Junction.Bridge L i x <;>
      simp [rate,a,k] <;> try have := u a
    all_goals omega
  have k := bridge l m n
  simp only [l,m,n] at u ⊢
  by_cases a : Clear L i x <;> simp [rate,a,k] <;> try have := u a
  all_goals omega


/-- The only sites where the full ordinary price is needed. -/
noncomputable def bright (L : List (Box d)) (x : Window d) :=
  if count L x = 2 ∧ (crowd L x = 3 ∨ crowd L x = 4) ∧
    ∃ i, Gold L i x ∧ Clear L i x then 1 else 0

private theorem extra (L : List (Box d)) (x : Window d) :
    Front.rich L x + bonus L x ≤ crowd L x := by
  unfold bonus;split
  · rename_i u
    obtain ⟨n,j,s,t⟩ := u
    have no : ¬ Gold L j x := by
      intro g
      have e := (step_gold g).2
      rw [←t,put_back] at e;contradiction
    have f (k) : HubBox.g L x k + (if k=j then 1 else 0) ≤ vote L x k := by
      by_cases q : k=j
      · subst k;simp [HubBox.g,no,vote,s]
      by_cases g : Gold L k x
      · simp [HubBox.g,q,g,vote,(step_gold g).1]
      simp [HubBox.g,q,g]
    have m := sumI_mono f
    rw [sumI_add,sumI_delta] at m
    exact m
  rw [Nat.add_zero]
  exact Nat.le_trans (Front.subset L x) (limited L x)

private theorem lone (g : Gold L i x) (z : count L x = 0) : crowd L x = 1 := by
  obtain ⟨v,p⟩ := g.2
  have n : axis x i = none := by
    cases r : axis x i with
    | none => rfl
    | some k =>
      have l := pos_of_pure p k
      rw [put_twice,←r,put_back] at l;omega
  have l := p.2.1
  rw [axis_put_self] at l
  have f := p.1.2.2.1
  rw [l,←n,put_back] at f;exact f

private theorem seat (h : Double L) (w : Five L) (x : Window d) :
    sumI (fun i => take L i x) + 180*Vault.goldSeat L 1 x +
      180*dark L x + 180*Junction.large L x ≤ 180 + 36*bright L x := by
  by_cases e : ∃ i, Gold L i x
  case neg =>
    have no (i) : ¬ Gold L i x := fun a => e ⟨i,a⟩
    have zero : ¬ 18 < Junction.bill L x := by
      intro p
      have := (Junction.large_full p).1
      simp [Front.rich,no,sumI_zero] at this
    simp [take,no,sumI_zero,Vault.goldSeat,Junction.large,zero,dark];split <;> omega
  obtain ⟨i,g⟩ := e
  have le (k : Nat) (b : ∀ j, Gold L j x → (if Clear L j x then 6 else 5) ≤ k) :
      sumI (fun j => take L j x) ≤
        k * ((rate (crowd L x) + 3*bonus L x) * Front.rich L x) := by
    unfold Front.rich
    rw [←sumI_mul,←sumI_mul]
    apply sumI_mono;intro j
    by_cases l : Gold L j x
    · simp only [take,l,ite_true,Nat.mul_one]
      exact Nat.mul_le_mul_right _ (b _ l)
    simp [take,l]
  have top := le 6 (by intro j a;split <;> decide)
  have u := extra L x
  have cap := (crowd_size w (step_gold g).1).2
  have b : bonus L x ≤ 1 := by unfold bonus;split <;> decide
  by_cases z : count L x = 0
  · have a := lone g z
    have no : ¬ 18 < Junction.bill L x := by
      intro v;have := five w (Junction.large_full v).1;omega
    have q : bonus L x = 0 := by simp [bonus,z]
    simp [q,a,rate] at top
    simp [Vault.goldSeat,a,z,dark,Junction.large,no,top,show ∃ i, Gold L i x from ⟨i,g⟩]
  have p := positive h g.1.1 z
  simp only [Vault.goldSeat,p,dark,show ¬4 ≤ (2:Nat) by decide,ite_false,ite_true]
  have lim : (rate (crowd L x) + 3*bonus L x) * Front.rich L x ≤ 36 := by
    rcases (show bonus L x = 0 ∨ bonus L x = 1 by omega) with q|q <;>
      unfold rate <;> rw [q] <;> split <;> try split
    all_goals omega
  by_cases v : 18 < Junction.bill L x
  · have n := (Junction.large_full v).1
    have m := five w n
    have q : bonus L x = 0 := by omega
    simp [m,rate,q] at top
    simp [Junction.large,v,top]
  simp [Junction.large,v]
  by_cases f : ∃ j, Gold L j x ∧ Clear L j x
  · by_cases n : crowd L x = 3 ∨ crowd L x = 4
    · rw [bright,ite_eq_left ⟨p,n,f⟩];omega
    have r : rate (crowd L x) = 0 := by
      unfold rate;split <;> try split
      all_goals omega
    rw [r] at top
    rcases (show bonus L x = 0 ∨ bonus L x = 1 by omega) with q|q <;>
      rw [q] at top <;> omega
  have lo := le 5 (by
    intro j a
    have e : ¬Clear L j x := fun c => f ⟨j,a,c⟩
    simp [e])
  omega

theorem price (h : Double L) (w : Five L) :
    5 * census 1 1 (Junction.bill L) + 15 * census 1 1 (dark L) +
      15 * census 1 1 (Junction.large L) ≤ 15 * 4^d + 3 * census 1 1 (bright L) := by
  have p := (Vault.prism_seats (L:=L) (K:=fun _ => 1) (by intro x i s u;rfl)).1
  have one (f : Window d → Nat) : subtotal (fun _ => 1) f = census 1 1 f := by
    simp only [subtotal,Nat.one_mul]
  simp only [one] at p
  have q := census_mono 1 1 (seat h w)
  simp only [census_add,census_mul,census_const,show 1+3*1=4 by rfl,census_sumI] at q
  have s (i) : 6 * census 1 1 (tip L i) ≤ census 1 1 (take L i) := by
    have a := census_mono 1 1 (fun x => (line_cap w i x).1)
    rw [average,average,census_mul] at a;omega
  have b := sumI_mono s
  rw [sumI_mul] at b
  have m := census_mono 1 1 (point_cap L)
  rw [census_mul,census_sumI] at m;omega

theorem strict (h : Double L) (w : Five L) {g : Fin d → Window d → Nat}
    (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (budget : 5*4^d + census 1 1 (bright L) + 95*Prism.chosen g ≤
      95*census 1 1 (Prism.seen g) + 35*census 1 1 (residue L) +
      5*census 1 1 (Junction.large L)) :
    2^d < L.length := by
  have := price h w
  have := Prism.union h ok
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega


def parity (M : Fin d → Nat) (x : Window d) :=
  sumI (fun j => if axis x j = none then M j else 0) % 2

private theorem toggle (M : Fin d → Nat) (m : M i = 1) (x : Window d) (u : Fin 3) :
    parity M (put x i none) + parity M (put x i (some u)) = 1 := by
  have e (j) : (if axis (put x i none) j = none then M j else 0) =
      (if axis (put x i (some u)) j = none then M j else 0) + (if j=i then 1 else 0) := by
    by_cases q : j=i
    · subst j;simp [axis_put_self,m]
    simp [q,axis_put_other _ _ _ _ (Ne.symm q)]
  unfold parity;rw [funext e,sumI_add,sumI_delta];omega

private noncomputable def grant (L : List (Box d)) (i : Fin d) (x : Window d) :=
  take L i x + (if Gold L i x ∧ count L x = 0 then 180 else 0)

private theorem grant_line (w : Five L) (M : Fin d → Nat) (i : Fin d)
    (m : ∀ y, Gold L i y → M i = 1) (x : Window d) :
    allAt i (fun y => 6 * tip L i y) x ≤ allAt i (fun y => parity M y * grant L i y) x := by
  by_cases g : Gold L i x
  case neg =>
    have z (u) : tip L i (put x i u) = 0 := ite_eq_right (mt (gold_fixed L i x u).mp g)
    simp [allAt,sum4,sum3,z]
  obtain ⟨a,b⟩ := line_cap w i x
  have t := toggle M (m x g) x
  have p := (step_gold g).2
  have s : crowd L (put x i none) = 1 := by
    obtain ⟨u,r⟩ := g.2
    have e := r.2.1
    rw [axis_put_self] at e;subst u;exact r.1.2.2.1
  have val : grant L i (put x i none) = 180 := by
    simp [grant,take,rate,s,gold_fixed,g,p,bonus]
  have l (u : Fin 3) : take L i (put x i (some u)) ≤ grant L i (put x i (some u)) :=
    Nat.le_add_right _ _
  by_cases o : parity M (put x i none) = 1
  · simp only [allAt,sum4,sum3,o,val,Nat.one_mul] at b ⊢;omega
  have u (v) : parity M (put x i (some v)) = 1 := by have := t v;omega
  have z : take L i (put x i none) = 0 := by simp [take,rate,s,p,bonus]
  simp only [allAt,sum4,sum3,z,u,Nat.one_mul] at a ⊢
  have := l 0;have := l 1;have := l 2
  omega

theorem parity_pay (h : Double L) (w : Five L) (M : Fin d → Nat)
    (fixed : ∀ x i, Gold L i x → component L i = M) :
    census 1 1 (Junction.bill L) ≤ 6 * census 1 1 (parity M) := by
  have a (i) (y) (g : Gold L i y) : M i = 1 := by
    rw [←fixed y i g];simp [component,Path.nil]
  have each (i) : 6 * census 1 1 (tip L i) ≤ census 1 1 (fun y => parity M y * grant L i y) := by
    have r := census_mono 1 1 (grant_line w M i (a i))
    rw [average,average,census_mul] at r;omega
  have q := sumI_mono each
  rw [sumI_mul] at q
  have cap (x) : sumI (fun i => parity M x * grant L i x) ≤ 180 * parity M x := by
    rw [sumI_mul]
    by_cases z : parity M x = 0
    · simp [z]
    have darken : bright L x = 0 := by
      apply ite_eq_right
      rintro ⟨n,_,i,g,c⟩
      have u (j) : (if axis x j = none then M j else 0) = 0 := by
        rw [←fixed x i g]
        by_cases r : i=j
        · subst j
          have t : axis x i ≠ none := by
            intro v;have o := (step_gold g).2;rw [←v,put_back] at o;omega
          simp [t]
        by_cases l : component L i j = 1
        · simp [c j r l]
        have b : component L i j ≤ 1 := by unfold component;split <;> decide
        simp [show component L i j=0 by omega]
      exact z (by simp [parity,u,sumI_zero])
    have u := seat h w x
    rw [darken] at u
    have f : sumI (fun i => if Gold L i x ∧ count L x = 0 then 180 else 0) ≤
        180 * Vault.goldSeat L 1 x := by
      by_cases p : ∃ i, Gold L i x ∧ count L x = 0
      case neg =>
        have k (i) : ¬ (Gold L i x ∧ count L x = 0) := fun q => p ⟨i,q⟩
        simp [k,sumI_zero]
      obtain ⟨i,g,n⟩ := p
      have t : crowd L x = 1 := by
        obtain ⟨v,p⟩ := g.2
        have m : axis x i = none := by
          cases r : axis x i with
          | none => rfl
          | some k =>
            have l := pos_of_pure p k
            rw [put_twice,←r,put_back] at l;omega
        have b := p.2.1
        rw [axis_put_self] at b
        have k := p.1.2.2.1;rw [b,←m,put_back] at k;exact k
      rw [show Vault.goldSeat L 1 x = 1 by simp [Vault.goldSeat,t,n,show ∃ i, Gold L i x from ⟨i,g⟩]]
      rw [←t]
      unfold crowd;rw [←sumI_mul]
      apply sumI_mono;intro j
      split
      · rename_i q;simp [vote,(step_gold q.1).1]
      exact Nat.zero_le _
    rw [Nat.mul_comm 180]
    apply Nat.mul_le_mul_left
    unfold grant;rw [sumI_add];omega
  have b := census_mono 1 1 cap
  rw [census_sumI,census_mul] at b
  have m := census_mono 1 1 (point_cap L)
  rw [census_mul,census_sumI] at m
  omega

/-- The common part of the two line-payment rules. The first seat
is an alternative to the three ordinary offers, not an additional charge. -/
private noncomputable def units (L : List (Box d)) (i : Fin d) (x : Window d) :=
  (if count L x = 0 then 36 else rate (crowd L x) + 3*bonus L x) *
    (if Gold L i x then 1 else 0)

private theorem unit_cap (w : Five L) (x : Window d) :
    sumI (fun i => units L i x) ≤ 36 := by
  unfold units;rw [sumI_mul]
  change _ * Front.rich L x ≤ _
  have u := extra L x
  by_cases e : ∃ i, Gold L i x
  case neg =>
    have no (i) : ¬ Gold L i x := fun a => e ⟨i,a⟩
    simp [Front.rich,no,sumI_zero]
  obtain ⟨i,g⟩ := e
  have cap := (crowd_size w (step_gold g).1).2
  split
  · rename_i z
    have := lone g z;omega
  have b : bonus L x ≤ 1 := by unfold bonus;split <;> decide
  rcases (show bonus L x = 0 ∨ bonus L x = 1 by omega) with q|q <;>
    unfold rate <;> rw [q] <;> split <;> try split
  all_goals omega

/-- Integer dual for a price function on the full grid. No relationship
between distinct components is imposed on the fields of the cover. -/
theorem twoSided (w : Five L) (K : Nat) (p : Window d → Nat)
    (rule : ∀ i x, Gold L i x → ∃ u, (∀ v : Fin 3, p (put x i (some v)) = u) ∧
      6*K ≤ 6*p (put x i none) + (if Clear L i x then 5*u else 6*u)) :
    K*census 1 1 (Junction.bill L) ≤ 6*census 1 1 p := by
  have line (i : Fin d) (x : Window d) :
      6*K*allAt i (tip L i) x ≤ allAt i (fun y => 5*p y * units L i y) x := by
    by_cases g : Gold L i x
    case neg =>
      have z (u) : tip L i (put x i u) = 0 := ite_eq_right (mt (gold_fixed L i x u).mp g)
      simp [allAt,sum4,sum3,z]
    obtain ⟨u,fix,price⟩ := rule i x g
    obtain ⟨a,b⟩ := line_cap w i x
    have s := (step_gold g).2
    obtain ⟨j,z⟩ := g.2
    have H : crowd L (put x i none) = 1 := by
      have e := z.2.1
      rw [axis_put_self] at e;subst j;exact z.1.2.2.1
    have no : take L i (put x i none) = 0 := by simp [take,rate,H,s,bonus]
    have r (v : Fin 3) : count L (put x i (some v)) = 2 := by
      have := pos_of_pure z v; rwa [put_twice] at this
    have k (v : Fin 3) : take L i (put x i (some v)) =
        (if Clear L i x then 6 else 5) * units L i (put x i (some v)) := by
      simp [take,units,r,fixedClear,gold_fixed,g]
    have z0 : units L i (put x i none) = 36 := by simp [units,s,gold_fixed,g]
    let T := allAt i (tip L i) x
    let P := sum3 fun v => units L i (put x i (some v))
    have a1 : 6*T ≤ (if Clear L i x then 6 else 5) * P := by
      simp only [T,P,allAt,sum4,sum3,no,k,Nat.zero_add,Nat.mul_add] at a ⊢
      exact a
    have b1 : 6*T ≤ 180 := by
      simp only [T,allAt,sum4,sum3,Nat.mul_add] at b ⊢;exact b
    have q : (if Clear L i x then 5*u else 6*u)*T ≤ 5*u*P := by
      by_cases e : Clear L i x
      · rw [ite_eq_left e] at a1 ⊢
        exact Nat.mul_le_mul_left _ (by omega)
      rw [ite_eq_right e] at a1 ⊢
      rw [Nat.mul_comm 6 u,Nat.mul_comm 5 u,Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ a1
    have m := Nat.mul_le_mul_left (p (put x i none)) b1
    rw [←Nat.mul_assoc,Nat.mul_comm _ 6,Nat.mul_comm _ 180] at m
    apply Nat.le_trans (Nat.mul_le_mul_right T price)
    rw [Nat.add_mul]
    apply Nat.le_trans (Nat.add_le_add m q)
    simp only [P,allAt,sum4,sum3,fix,z0,Nat.mul_add,Nat.mul_comm (5*p _) 36,
      ←Nat.mul_assoc,show 36*5=180 by rfl]
    exact Nat.le_refl _
  have each (i) : 6*K*census 1 1 (tip L i) ≤
      census 1 1 (fun y => 5*p y * units L i y) := by
    have a := census_mono 1 1 (line i)
    rw [census_mul,average,average,Nat.mul_left_comm] at a;omega
  have top (x) : sumI (fun i => 5*p x * units L i x) ≤ 180*p x := by
    rw [sumI_mul]
    have q := Nat.mul_le_mul_left (5*p x) (unit_cap w x)
    rwa [Nat.mul_comm _ 36,←Nat.mul_assoc,show 36*5=180 by rfl] at q
  have a := sumI_mono each
  have b := census_mono 1 1 top
  rw [census_mul,census_sumI] at b
  rw [sumI_mul] at a
  have c := census_mono 1 1 (point_cap L)
  rw [census_mul,census_sumI] at c
  have t := Nat.le_trans (Nat.mul_le_mul_left (6*K) c) (Nat.le_trans a b)
  rw [Nat.mul_left_comm] at t
  simp only [Nat.mul_assoc] at t
  omega

end Ternary.Surge
