import Ternary.SpanPay

/-! Reverse counting on ordinary three-change cells. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}

private theorem spoke (h : Double L) (w : Five L) (e : 21 < Junction.bill L x)
    (p : Centre L x b c) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) (g : HubBox.Triangle L x b i j k)
    (v : Cut) (n : v ≠ none) (a : axis x i ≠ v) :
    ¬ (serves L j (put x i v) ∧ serves L k (put x i v)) := by
  intro m
  obtain ⟨hi,hj,hk,ij,_,ki,u,_,r⟩ := g
  have nn := (Junction.large_full (by omega : 18 < Junction.bill L x)).1
  have z := tournament h w p nn rb rc qb qc hk hi ki
  have q := alternate h w p nn rb rc hi j
  simp only [HubBox.g,hj,ite_true,ite_eq_right ij.symm] at q
  obtain ⟨pb,pc,ne⟩ := p.sides h (step_gold hi)
  let F := fun t : Cut => if t=v then 1 else 0
  have t := order _ _ _ pb pc ne (at_side p.2.1 i) (at_side p.2.2.1 i) F
  have l : sum4 F = 1 := by
    cases v with
    | none => contradiction
    | some s =>
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> simp [F,sum4,sum3]
  rw [l] at t
  simp only [F,Ne.symm n,ite_false,a,Nat.zero_add] at t
  split at t
  · rename_i a
    have b1 : vote L (flip b x i) k = 1 := by
      unfold Chart.flip;rw [a];exact ite_eq_left m.2
    omega
  split at t
  · rename_i a
    have b1 : vote L (flip c x i) j = 1 := by
      unfold Chart.flip;rw [a];exact ite_eq_left m.1
    omega
  contradiction

private theorem around (g : HubBox.Triangle L x b i j k) : HubBox.Triangle L x b j k i := by
  obtain ⟨a,b,c,l,m,n,u,v,t⟩ := g
  exact ⟨b,c,a,m,n,l,v,t,u⟩

private theorem ext_row (x y : Window d) (h : ∀ i, axis x i = axis y i) : x = y := by
  induction d with
  | zero => rfl
  | succ n ih => exact Prod.ext (h 0) (ih x.2 y.2 (fun j => h j.succ))

private theorem row_eq (e : ∀ t, i ≠ t → axis x t = axis z t) :
    put x i (axis z i) = z := by
  apply ext_row;intro t
  by_cases a : i=t
  · subst t; rw [axis_put_self]
  rw [axis_put_other _ _ _ _ a];exact e t a

private theorem apart_one (h : Double L) (w : Five L) (e : 21 < Junction.bill L x)
    (ez : 21 < Junction.bill L z) (q : Gold L i x) (ne : x ≠ z) (nz : axis z i ≠ none)
    (same : ∀ t, i ≠ t → axis x t = axis z t) : False := by
  have r := row_eq same
  have n := five w (Junction.large_full (by omega : 18 < Junction.bill L z)).1
  have m : arm L z = 1 := by
    cases s : axis z i with
    | none => contradiction
    | some k =>
      rw [s] at r
      rw [←r]
      exact ord_arm h w (by omega : 18 < Junction.bill L x) q k (r ▸ ne.symm)
  simp [arm,n] at m


def Member (L : List (Box d)) (y x : Window d) :=
  21 < Junction.bill L x ∧ Tri L x y

def Same (x z y : Window d) :=
  ∀ i, axis x i ≠ axis y i ↔ axis z i ≠ axis y i

private theorem member_info (t : Member L y x) (i : Fin d)
    (a : axis x i ≠ axis y i) : Gold L i x ∧ axis x i ≠ none ∧ axis y i ≠ none := by
  obtain ⟨_,b,c,r,s,q,_,_,_,_,_,⟨u,v,z,_⟩,f⟩ := t
  have m : i=r ∨ i=s ∨ i=q := Classical.byContradiction fun no => a ((f i).2 no).symm
  have h := (f i).1 m
  exact ⟨by rcases m with rfl|rfl|rfl <;> assumption,h.1,h.2.1⟩

private theorem same_out (s : Same x z y) (f : Fan x y i j k) (t : Fin d)
    (l : i ≠ t) (m : j ≠ t) (r : k ≠ t) : axis x t = axis z t := by
  have a := (f t).2 (by grind)
  have b := s t
  grind

private theorem two_diff (h : Double L) (w : Five L) (_a : Member L y x)
    (b : Member L y z) (c : Member L y u) (s : Same x z y) (v : Same x u y)
    (f : Fan x y i j k) (ne : z ≠ u) :
    ¬ (axis z i = axis u i ∧ axis z j = axis u j) ∧
    ¬ (axis z j = axis u j ∧ axis z k = axis u k) ∧
    ¬ (axis z k = axis u k ∧ axis z i = axis u i) := by
  have no (r : Fin d) (m : r=i ∨ r=j ∨ r=k) (p : ∀ t, r ≠ t →
      t=i ∨ t=j ∨ t=k → axis z t = axis u t) : False := by
    have t := ((f r).1 m).2.2
    apply apart_one h w b.1 c.1 (member_info b r ((s r).mp t)).1 ne
      (member_info c r ((v r).mp t)).2.1
    intro t l
    by_cases q : t=i ∨ t=j ∨ t=k
    · exact p t l q
    have a := (f t).2 q
    have b := s t;have c := v t
    grind
  refine ⟨fun l => no k (by simp) ?_,fun l => no i (by simp) ?_,fun l => no j (by simp) ?_⟩
  all_goals grind

private theorem two_choices (a b c d : Cut)
    (na : a ≠ none) (nb : b ≠ none) (nc : c ≠ none) (nd : d ≠ none)
    (u : a ≠ d) (v : b ≠ d) (w : c ≠ d) :
    a=b ∨ b=c ∨ c=a := by
  cases a <;> cases b <;> cases c <;> cases d <;> try contradiction
  simp only [ne_eq,Option.some.injEq] at *;omega

private theorem straddle (h : Double L) (w : Five L) (e : 21 < Junction.bill L x)
    (p : Centre L x b c) (rb : Regular L x b) (rc : Regular L x c)
    (qb : Quiet L x b) (qc : Quiet L x c) (g : HubBox.Triangle L x b i j k)
    (l : Member L y z) (r : Member L y u) (s : Same x z y) (v : Same x u y)
    (f : Fan x y i j k) (d : axis x i ≠ axis z i) (ez : axis z i = axis u i)
    (q : axis x j = axis z j) (t : axis x k = axis u k) : False := by
  have nz := (member_info l i ((s i).mp ((f i).1 (by simp)).2.2)).2.1
  apply spoke h w e p rb rc qb qc g _ nz d
  let m := put x i (axis z i)
  have l1 : axis m i = axis z i := axis_put_self _ _ _
  have l2 (r) (n : i ≠ r) : axis m r = axis x r := axis_put_other _ _ _ _ n
  have left : put z k (axis m k) = m := by
    apply row_eq;intro a ne
    by_cases ia : i=a
    · subst a;exact l1.symm
    rw [l2 a ia]
    by_cases ja : j=a
    · subst a;exact q.symm
    exact (same_out s f a ia ja ne).symm
  have right : put u j (axis m j) = m := by
    apply row_eq;intro a ne
    by_cases ia : i=a
    · subst a;exact (l1.trans ez).symm
    rw [l2 a ia]
    by_cases ka : k=a
    · subst a;exact t.symm
    exact (same_out v f a ia ne ka).symm
  have aj := (member_info r j ((v j).mp ((f j).1 (by simp)).2.2)).1
  have ak := (member_info l k ((s k).mp ((f k).1 (by simp)).2.2)).1
  have fj := keep (step_gold aj).1 (axis m j)
  have fk := keep (step_gold ak).1 (axis m k)
  rw [right] at fj;rw [left] at fk
  exact ⟨fj,fk⟩

private theorem turn (f : Fan x y i j k) : Fan x y j k i := by
  intro t;have := f t;grind

theorem no_three (h : Double L) (w : Five L) (a : Member L y x)
    (l : Member L y z) (r : Member L y u) (s : Same x z y) (v : Same x u y)
    (xz : x ≠ z) (xu : x ≠ u) (zu : z ≠ u) : False := by
  obtain ⟨e,b,c,i,j,k,p,rb,rc,qb,qc,g,f⟩ := a
  have t (a : Fin d) (m : a=i ∨ a=j ∨ a=k) :
      axis x a=axis z a ∨ axis z a=axis u a ∨ axis u a=axis x a := by
    have q := (f a).1 m
    have d := (s a).mp q.2.2
    have m := (v a).mp q.2.2
    exact two_choices _ _ _ _ q.1 (member_info l a d).2.1
      (member_info r a m).2.1 q.2.1 q.2.2 d m
  have a : Member L y x := ⟨e,b,c,i,j,k,p,rb,rc,qb,qc,g,f⟩
  have m : Same x x y := fun _ => Iff.rfl
  have ix := two_diff h w a a l m s f xz
  have jx := two_diff h w a a r m v f xu
  have kx := two_diff h w a l r s v f zu
  have ei := t i (by simp)
  have ej := t j (by simp)
  have ek := t k (by simp)
  have aa := straddle h w e p rb rc qb qc g l r s v f
  have ab := straddle h w e p rb rc qb qc g r l v s f
  have ba := straddle h w e p rb rc qb qc (around g) l r s v (turn f)
  have bb := straddle h w e p rb rc qb qc (around g) r l v s (turn f)
  have ca := straddle h w e p rb rc qb qc (around (around g)) l r s v (turn (turn f))
  have cb := straddle h w e p rb rc qb qc (around (around g)) r l v s (turn (turn f))
  grind


private theorem point_mass (x : Window d) :
    census 1 1 (fun y => if y=x then 1 else 0) = 1 := by
  have eq (x y : Window d) : Shell (fun _ => 0) y x ↔ y=x := by
    constructor
    · intro h;apply ext_row;intro i
      have q := h i
      simp only [slot,show (0:Nat) ≠ 1 by decide,ite_false] at q;exact q.symm
    rintro rfl i; simp [slot]
  have t := card_shell (fun _ => 0) x
  unfold shell at t
  simp only [eq,sumI_zero,Nat.pow_zero] at t
  exact Nat.le_antisymm t (delta x)

def Twin (L : List (Box d)) (y x : Window d) :=
  ∃ z, Member L y z ∧ Same x z y ∧ x ≠ z

noncomputable def token (L : List (Box d)) (y x : Window d) :=
  if Twin L y x then 1 else 2

theorem cell_cap (h : Double L) (w : Five L) (y : Window d) (P : Window d → Prop)
    [DecidablePred P] (m : ∀ x, P x → Member L y x)
    (s : ∀ x z, P x → P z → Same x z y) :
    census 1 1 (fun x => if P x then token L y x else 0) ≤ 2 := by
  by_cases ex : ∃ x, P x
  case neg =>
    have n (x) : ¬ P x := fun p => ex ⟨x,p⟩
    simp [n,census_const]
  obtain ⟨x,p⟩ := ex
  obtain ⟨z,pz,t⟩ : ∃ z, P z ∧ ∀ u, P u → u=x ∨ u=z := by
    by_cases ez : ∃ z, P z ∧ x ≠ z
    · obtain ⟨z,q,xz⟩ := ez
      refine ⟨z,q,?_⟩;intro u r
      by_cases a : u=x
      · exact .inl a
      exact .inr (Classical.byContradiction fun k => no_three h w (m x p) (m z q)
        (m u r) (s x z p q) (s x u p r) xz (Ne.symm a) (Ne.symm k))
    exact ⟨x,p,fun u r => .inl (Classical.byContradiction fun k => ez ⟨u,r,Ne.symm k⟩)⟩
  have l (u) : (if P u then token L y u else 0) ≤ (if u=x then 1 else 0) + (if u=z then 1 else 0) := by
    by_cases a : P u
    case neg => simp [a]
    rw [ite_eq_left a]
    by_cases b : x=z
    · subst z; have v : u=x := by have := t u;grind
      simp [token,v];split <;> omega
    have bx : Twin L y x := ⟨z,m z pz,s x z p pz,b⟩
    have bz : Twin L y z := ⟨x,m x p,s z x pz p,Ne.symm b⟩
    rcases t u a with rfl|rfl <;> simp [token,bx,bz]
  have := census_mono 1 1 l
  rw [census_add,point_mass,point_mass] at this;exact this

private def pair (M : Fin d → Nat) (i j : Fin d) :=
  if i=j then 0 else M i * M j

private theorem pairs_count (M : Fin d → Nat) (bit : ∀ i, M i ≤ 1) :
    (sumI fun i => sumI (pair M i)) + sumI M = sumI M * sumI M := by
  have e (i : Fin d) :
      sumI (pair M i) + M i = sumI M * M i := by
    have a (j) : pair M i j + M i * (if j=i then 1 else 0) = M i * M j := by
      by_cases q : i=j
      · subst j
        rcases (show M i = 0 ∨ M i = 1 by have := bit i;omega) with v|v <;> simp [pair,v]
      simp [pair,q,Ne.symm q]
    have t := congrArg sumI (funext a)
    rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one,sumI_mul,Nat.mul_comm] at t
    omega
  have t := congrArg sumI (funext e)
  rw [sumI_add,sumI_mul] at t;exact t

private def rest (M : Fin d → Nat) (x y : Window d) (i : Fin d) :=
  if axis x i = axis y i then M i else 0

private theorem rest_bit {M : Fin d → Nat} (bit : ∀ i, M i ≤ 1) (x y : Window d) (i) :
    rest M x y i ≤ 1 := by unfold rest;split <;> simp [bit]

private theorem rest_two {M : Fin d → Nat} (size : sumI M = 5)
    (m : Member L y x) (cover : ∀ r, Gold L r x → M r = 1) :
    sumI (rest M x y) = 2 := by
  obtain ⟨_,b,c,r,s,t,_,_,_,_,_,⟨u,v,z,rs,st,tr,_⟩,f⟩ := m
  have e (i : Fin d) :
      rest M x y i + (if i=r then 1 else 0) + (if i=s then 1 else 0) +
        (if i=t then 1 else 0) = M i := by
    by_cases a : i=r ∨ i=s ∨ i=t
    · have n := ((f i).1 a).2.2
      unfold rest; rw [ite_eq_right n]
      rcases a with rfl|rfl|rfl <;> simp [cover _ u,cover _ v,cover _ z,rs,st,tr,
        Ne.symm rs,Ne.symm st,Ne.symm tr]
    have e := ((f i).2 a).symm
    simp only [rest,e,ite_true];grind
  have t := congrArg sumI (funext e)
  simp only [sumI_add,sumI_delta] at t;omega

private theorem chosen {R : Fin d → Nat} (size : sumI R = 2)
    (a : pair R i j ≠ 0) (t : Fin d) :
    R t = (if t=i then 1 else 0) + (if t=j then 1 else 0) := by
  have n : i ≠ j := by intro q;simp [pair,q] at a
  have p : R i ≠ 0 := by intro q;simp [pair,q] at a
  have q : R j ≠ 0 := by intro r;simp [pair,r] at a
  have l (u) : (if u=i then 1 else 0) + (if u=j then 1 else 0) ≤ R u := by
    by_cases e : u=i
    · subst u;simp [n];omega
    by_cases f : u=j
    · subst u;simp [Ne.symm n];omega
    simp [e,f]
  exact (full_sum l (by rw [sumI_add,sumI_delta,sumI_delta,size]) t).symm

theorem block_cells (h : Double L) (w : Five L) (y : Window d) (P : Window d → Prop)
    [DecidablePred P] (m : ∀ x, P x → Member L y x)
    (M : Fin d → Nat) (bit : ∀ i, M i ≤ 1) (size : sumI M = 5)
    (cover : ∀ x, P x → ∀ r, Gold L r x → M r = 1) :
    census 1 1 (fun x => if P x then token L y x else 0) ≤ 20 := by
  let f (i j : Fin d) (x : Window d) := if P x then token L y x * pair (rest M x y) i j else 0
  have tt (x) (p : P x) := rest_two size (m x p) (cover x p)
  have e (i j : Fin d) : census 1 1 (f i j) ≤ 2 * pair M i j := by
    let Q (x : Window d) := P x ∧ pair (rest M x y) i j ≠ 0
    have key (x : Window d) (a : Q x) (u) :
        axis x u ≠ axis y u ↔ M u = 1 ∧ u ≠ i ∧ u ≠ j := by
      have v := chosen (tt x a.1) a.2 u
      unfold rest at v
      constructor
      · intro d
        have g := (member_info (m x a.1) u d).1
        exact ⟨cover _ a.1 u g,by rw [ite_eq_right d] at v;grind⟩
      intro b q
      rw [ite_eq_left q,b.1] at v;grind
    have s := cell_cap h w y Q (fun x a => m _ a.1)
      (fun x z p q r => (key _ p r).trans (key _ q r).symm)
    have l (x) : f i j x ≤ pair M i j * (if Q x then token L y x else 0) := by
      unfold f
      by_cases a : Q x
      · rw [ite_eq_left a,ite_eq_left a.1,Nat.mul_comm (pair M i j)]
        apply Nat.mul_le_mul_left
        unfold pair rest;split <;> (repeat' split) <;> simp
      rw [ite_eq_right a,Nat.mul_zero]
      unfold Q at a;split <;> grind
    have r := census_mono 1 1 l
    rw [census_mul] at r
    rw [Nat.mul_comm 2];exact Nat.le_trans r (Nat.mul_le_mul_left _ s)
  have p (x) : (sumI fun i => sumI fun j => f i j x) =
      2 * (if P x then token L y x else 0) := by
    by_cases a : P x
    · have t := pairs_count _ (rest_bit bit x y)
      rw [tt x a] at t
      simp only [f,a,ite_true,sumI_mul]
      have r : (sumI fun i => sumI (pair (rest M x y) i)) = 2 := by omega
      rw [r,Nat.mul_comm]
    simp [f,a,sumI_zero]
  have a := census_mono 1 1 (fun x => Nat.le_of_eq (p x).symm)
  simp only [census_sumI,census_mul] at a
  have c := sumI_mono (fun i => sumI_mono (e i))
  simp only [sumI_mul] at c
  have t := pairs_count M bit
  rw [size] at t;omega

private theorem fixed_block (w : Five L) (e : 21 < Junction.bill L x) (g : Gold L i x) :
    HubBox.g L x = component L i := by
  have le (j) : HubBox.g L x j ≤ component L i j := by
    by_cases q : Gold L j x
    · simp [HubBox.g,q,component,linked (step_gold g).1 (step_gold q).1]
    simp [HubBox.g,q]
  have a : sumI (HubBox.g L x) = 5 :=
    (Junction.large_full (by omega : 18 < Junction.bill L x)).1
  exact funext (full_sum le (Nat.le_antisymm (sumI_mono le) (by have := w i;omega)))

private theorem split_tri (h : Double L) (w : Five L) (y : Window d) (n : Nat)
    (P : Window d → Prop) [DecidablePred P] (M : Fin d → Nat)
    (size : sumI M = n) (sites : ∀ x, P x → Member L y x)
    (axes : ∀ x, P x → ∀ i, HubBox.g L x i ≤ M i) :
    census 1 1 (fun x => if P x then token L y x else 0) ≤ 20 * (n / 5) := by
  induction n using Nat.strongRecOn generalizing P M with
  | ind n ih =>
    by_cases yes : ∃ u, P u
    case neg =>
      have z (x) : ¬P x := fun px => yes ⟨x,px⟩
      simp [z,census_const]
    obtain ⟨u,pu⟩ := yes
    have e := (sites u pu).1
    let K := HubBox.g L u
    let Q := fun x => P x ∧ HubBox.g L x = K
    let R := fun x => P x ∧ HubBox.g L x ≠ K
    have a : sumI K = 5 := (Junction.large_full (by omega : 18 < Junction.bill L u)).1
    have one : census 1 1 (fun x => if Q x then token L y x else 0) ≤ 20 := by
      refine block_cells h w y Q (fun _ p => sites _ p.1) K ?_ a ?_
      · intro i;unfold K HubBox.g;split <;> omega
      intro x q i g;rw [←q.2];simp [HubBox.g,g]
    let N := fun i => M i - K i
    have l : sumI N + 5 = n := by
      rw [←a,←sumI_add,←size]
      apply congrArg sumI;funext i;exact Nat.sub_add_cancel (axes _ pu i)
    have le (x) (p : R x) (i) : HubBox.g L x i ≤ N i := by
      by_cases g : Gold L i x
      · have v : ¬Gold L i u := fun t => p.2
          ((fixed_block w (sites _ p.1).1 g).trans (fixed_block w e t).symm)
        have := axes x p.1 i
        simpa [N,K,HubBox.g,v] using this
      simp [HubBox.g,g]
    have rest := ih (sumI N) (by omega) R N rfl (fun x p => sites x p.1) le
    have b (x) : (if P x then token L y x else 0) ≤
        (if Q x then token L y x else 0) + (if R x then token L y x else 0) := by
      by_cases s : HubBox.g L x = K <;> simp [Q,R,s]
    have both := census_mono 1 1 b
    rw [census_add] at both
    omega


noncomputable def weighted (L : List (Box d)) (y x : Window d) :=
  if 21 < Junction.bill L x ∧ Tri L x y then token L y x else 0

noncomputable def boosted (L : List (Box d)) (x : Window d) :=
  census 1 1 (fun y => dark L y * weighted L y x)

noncomputable def customers (L : List (Box d)) (y : Window d) := census 1 1 (weighted L y)

theorem by_blocks (h : Double L) (w : Five L) (y : Window d) :
    customers L y ≤ 20 * (sumI (mask L) / 5) := by
  apply split_tri h w y _ (fun x => 21 < Junction.bill L x ∧ Tri L x y)
    (mask L) rfl (fun _ p => p)
  intro x p i
  by_cases b : Gold L i x
  · have e : 18 < Junction.bill L x := by have := p.1;omega
    have t : mask L i = 1 := ite_eq_left ⟨x,e,b⟩
    simp [HubBox.g,b,t]
  simp [HubBox.g,b]


theorem base_boost (L : List (Box d)) (x : Window d) :
    triples L x ≤ boosted L x := by
  apply census_mono;intro y;apply Nat.mul_le_mul_left
  unfold third weighted token
  split <;> (try split) <;> omega

private theorem witness (h : Double L) (w : Five L) (m : Member L y x)
    (f : Fan x y i j k) (t : Twin L y x) :
    ∃ z, Fan x z i j k ∧ count L z < 4 := by
  obtain ⟨z,p,s,n⟩ := t
  have d := two_diff h w m m p (fun _ => Iff.rfl) s f n
  by_cases eq : ∃ a, (a=i ∨ a=j ∨ a=k) ∧ axis x a = axis z a
  · obtain ⟨a,q,r⟩ := eq
    refine ⟨put z a (axis y a),?_,?_⟩
    · intro u
      by_cases b : a=u
      · subst u;rw [axis_put_self];exact f a
      rw [axis_put_other _ _ _ _ b]
      have o := s u
      constructor
      · intro e
        have hz := (f u).1 e
        exact ⟨hz.1,(member_info p u (o.mp hz.2.2)).2.1,by grind⟩
      intro e;have := (f u).2 e;grind
    have g := (member_info p a ((s a).mp ((f a).1 q).2.2)).1
    by_cases v : count L (put z a (axis y a)) = 0
    · omega
    have := positive h ((fixed L a z _).mpr g.1.1) v;omega
  refine ⟨z,?_,?_⟩
  · intro u
    have o := s u
    constructor
    · intro e
      have hz := (f u).1 e
      exact ⟨hz.1,(member_info p u (o.mp hz.2.2)).2.1,fun g => eq ⟨u,e,g⟩⟩
    intro e;have := (f u).2 e;grind
  have e := p.1
  have := (Junction.branches (by omega : Junction.bill L z ≠ 0)).1.1
  omega

private theorem entries (f : Window d → Nat) {D : List (Window d)}
    (nd : D.Nodup) (z : ∀ y ∈ D, f y = 1) : D.length ≤ census 1 1 f := by
  induction D generalizing f with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp nd
    let g := fun y => if y=v then 0 else f y
    have a := ih g t (by
      intro y p
      have ne : y ≠ v := fun q => n (q ▸ p)
      simp [g,ne,z y (List.mem_cons_of_mem _ p)])
    have l (y) : (if y=v then 1 else 0) + g y ≤ f y := by
      by_cases e : y=v
      · subst y;simp [g,z v (by simp)]
      simp [e,g]
    have p := census_mono 1 1 l
    rw [census_add] at p
    have := delta v
    rw [List.length_cons];omega


theorem full8 (h : Double L) (w : Five L) (e : 21 < Junction.bill L x)
    {D : List (Window d)} (nd : D.Nodup) (len : 8 ≤ D.length)
    (z : ∀ y ∈ D, 4 ≤ count L y ∧ Tri L x y ∧ Fan x y i j k) :
    16 ≤ boosted L x := by
  let M (a : Fin d) := if a=i ∨ a=j ∨ a=k then 1 else 0
  have size : sumI M ≤ 3 := by
    have l (a) : M a ≤ (if a=i then 1 else 0) + (if a=j then 1 else 0) +
        (if a=k then 1 else 0) := by unfold M;grind
    have := sumI_mono l
    simp only [sumI_add,sumI_delta] at this;exact this
  have ins (y) (f : Fan x y i j k) : shell M x y = 1 := by
    apply ite_eq_left;intro u
    by_cases a : u=i ∨ u=j ∨ u=k
    · have q := (f u).1 a; simp [slot,M,a,q.1,q.2.1,Ne.symm q.2.2]
    simp [slot,M,a,((f u).2 a).symm]
  have no (y) (q : y ∈ D) : ¬ Twin L y x := by
    intro t
    obtain ⟨v,f,small⟩ := witness h w ⟨e,(z y q).2.1⟩ (z y q).2.2 t
    have n : v ∉ D := fun r => Nat.not_le_of_gt small (z v r).1
    have a := entries (shell M x) (List.nodup_cons.mpr ⟨n,nd⟩) (by
      intro u l;rcases List.mem_cons.mp l with rfl|p
      · exact ins _ f
      exact ins _ (z u p).2.2)
    have r : census 1 1 (shell M x) ≤ 8 := Nat.le_trans (card_shell _ _)
      (Nat.pow_le_pow_right (by decide) size)
    rw [List.length_cons] at a;omega
  let f (y : Window d) := if y ∈ D then 1 else 0
  have v := entries f nd (by intro y p;simp [f,p])
  have l (y) : 2*f y ≤ dark L y * weighted L y x := by
    by_cases q : y ∈ D
    · simp [f,q,dark,(z y q).1,weighted,e,(z y q).2.1,token,no y q]
    simp [f,q]
  have a := census_mono 1 1 l
  rw [census_mul] at a;exact Nat.le_trans (by omega) a
end Ternary.Active.Refine.Foot.Offset.Front.Purse
