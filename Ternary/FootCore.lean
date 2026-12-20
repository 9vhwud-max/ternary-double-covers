import Ternary.IslandSize
import Ternary.ContactMoment

/-! A minimal deficient set with a single chosen line at each hole.
A positive window of multiplicity N must have at least N chosen lines.
Unlike an island the resulting core need not be closed under other moves. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {M : Fin d → Window d → Nat}

def degree (M : Fin d → Window d → Nat) (c : Window d) :=
  sumI (fun i => allAt i (M i) c)

structure Runs (L : List (Box d)) (K : Window d → Nat)
    (M : Fin d → Window d → Nat) : Prop where
  binary : ∀ x, K x ≤ 1
  mark : ∀ x, sumI (fun i => M i x) = K x * emptyAt L x
  stays : ∀ i x, M i x ≠ 0 → serves L i x ∧ ∀ u, K (put x i u) = 1

private theorem start (h : Double L) (b : ∀ c, K c ≤ 1) (cl : ClosedOn L K) :
    ∃ M, Runs L K M := by
  have ex (c : Window d) : ∃ q : Option (Fin d),
      (q = none ∧ K c * emptyAt L c = 0) ∨
      (∃ i, q = some i ∧ K c * emptyAt L c = 1 ∧ serves L i c) := by
    by_cases z : count L c = 0
    · by_cases k : K c = 0
      · exact ⟨none,.inl ⟨rfl,by simp [k]⟩⟩
      obtain ⟨i,e⟩ := live_at h z
      have := b c
      exact ⟨some i,.inr ⟨i,rfl,by simp [emptyAt,z]; omega,e⟩⟩
    exact ⟨none,.inl ⟨rfl,by simp [emptyAt,z]⟩⟩
  let q c := Classical.choose (ex c)
  refine ⟨fun i c => if some i = q c then 1 else 0,b,?_,?_⟩
  · intro c
    rcases Classical.choose_spec (ex c) with ⟨e,hc⟩|⟨i,e,hc,hi⟩ <;>
      simp [q,e,hc,sumI_delta,sumI_zero]
  intro i c
  rcases Classical.choose_spec (ex c) with ⟨e,hc⟩|⟨j,e,hc,hj⟩
  · simp [q,e]
  by_cases hij : i=j
  · subst i
    refine fun _ => ⟨hj,fun u => (cl c j hj u).trans ?_⟩
    unfold emptyAt at hc; split at hc <;> omega
  simp [q,e,hij]

theorem Runs.line (r : Runs L K M) (i : Fin d) (x : Window d)
    (nz : allAt i (M i) x ≠ 0) : serves L i x ∧ K x = 1 := by
  obtain ⟨u,hu⟩ : ∃ u, M i (put x i u) ≠ 0 := by
    apply Classical.byContradiction; intro no
    have z (u) : M i (put x i u) = 0 := Classical.byContradiction fun e => no ⟨u,e⟩
    simp [allAt,sum4,sum3,z] at nz
  have a := r.stays i _ hu
  simpa only [put_twice,put_back] using And.intro (keep a.1 (axis x i)) (a.2 (axis x i))

theorem Runs.unit (r : Runs L K M) (h : Double L) (i : Fin d) (x : Window d) :
    allAt i (M i) x ≤ 1 := by
  by_cases nz : allAt i (M i) x = 0
  · omega
  apply Nat.le_trans _ (odd_unique h i x (r.line i x nz).1.1.1)
  have aux (c) : M i c ≤ emptyAt L c := by
    have a := sumI_ge (fun j => M j c) i
    rw [r.mark] at a
    have := r.binary c
    by_cases hz : count L c = 0 <;> simp [emptyAt,hz] at a ⊢ <;> omega
  unfold allAt sum4 sum3
  exact Nat.add_le_add (aux _) (Nat.add_le_add (Nat.add_le_add (aux _) (aux _)) (aux _))

theorem Runs.own (r : Runs L K M) (h : Double L) (x : Window d) (z : count L x = 0)
    (i : Fin d) : allAt i (M i) x = M i x := by
    obtain ⟨a,b,c,_,_,perm⟩ := arrange (fun _ => 0) (axis x i)
    by_cases e : allAt i (M i) x = 0
    · unfold allAt at e ⊢; rw [←perm,put_back] at e ⊢; omega
    have u := odd_unique h i x (r.line i x e).1.1.1
    unfold allAt at u ⊢; rw [←perm,put_back] at u ⊢
    have ex (v) : M i v ≤ K v * emptyAt L v := by
      rw [←r.mark]; exact sumI_ge (fun j => M j v) i
    have ea := ex (put x i a); have eb := ex (put x i b); have ec := ex (put x i c)
    rw [show emptyAt L x = 1 by simp [emptyAt,z]] at u
    have ha : emptyAt L (put x i a) = 0 := by omega
    have hb : emptyAt L (put x i b) = 0 := by omega
    have hc : emptyAt L (put x i c) = 0 := by omega
    simp only [ha,hb,hc,Nat.mul_zero] at ea eb ec
    omega

theorem Runs.hole (r : Runs L K M) (h : Double L) (x : Window d) (z : count L x = 0) :
    degree M x = K x := by
  unfold degree; rw [funext (r.own h x z),r.mark]; simp [emptyAt,z]

theorem Runs.balance (r : Runs L K M) :
    census 1 1 (degree M) = 4 * subtotal K (emptyAt L) := by
  unfold degree subtotal
  rw [census_sumI 1 1 (fun i => allAt i (M i))]
  simp only [average,sumI_mul,←census_sumI 1 1 M,r.mark]

theorem Runs.off (r : Runs L K M) (x : Window d) (z : K x = 0) : degree M x = 0 := by
  have u (i) : allAt i (M i) x = 0 := Classical.byContradiction fun n => by
    have := (r.line i x n).2; omega
  simp only [degree,u,sumI_zero]

private def spike : {d : Nat} → Window d → Window d → Nat
  | 0, _, _ => 1
  | _+1, x,y => if y.1=x.1 then spike x.2 y.2 else 0

private theorem spike_eq (x : Window d) : spike x x = 1 := by
  induction d with
  | zero => rfl
  | succ n ih => simp [spike,ih]

private theorem spike_pos (x y : Window d) (h : spike x y ≠ 0) : y = x := by
  induction d with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    rw [spike] at h
    split at h
    · exact Prod.ext (by assumption) (ih _ _ h)
    contradiction

private theorem sample (x : Window d) (f : Window d → Nat) :
    census 1 1 (fun y => spike x y * f y) = f x := by
  induction d with
  | zero => exact Nat.one_mul _
  | succ n ih =>
    refine Eq.trans ?_ (ih x.2 (fun c => f (x.1,c)))
    rw [census]
    apply congrArg (census 1 1)
    funext c
    cases a : x.1 with
    | none => simp [spike,a]
    | some v =>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
        simp [spike,a]

private theorem sent (x : Window d) (M : Fin d → Window d → Nat) :
    census 1 1 (fun v => sumI (fun i => M i v * allAt i (spike x) v)) = degree M x := by
  rw [census_sumI 1 1 (fun i v => M i v * allAt i (spike x) v)]
  simp only [line_swap _ _ (spike x),sample,degree]

def Deficient (L : List (Box d)) (K : Window d → Nat) :=
  subtotal K (count L) < census 1 1 K

def Irreducible (L : List (Box d)) (K : Window d → Nat) :=
  ∀ J F, Runs L J F → (∀ c, J c ≤ K c) → census 1 1 J < census 1 1 K → ¬Deficient L J

theorem prune (h : Double L) (bound : ∀ c, K c ≤ 1) (cl : ClosedOn L K) (loss : Deficient L K) :
    ∃ J M, (∀ c, J c ≤ K c) ∧ Runs L J M ∧ Deficient L J ∧ Irreducible L J := by
  obtain ⟨M,b⟩ := start h bound cl
  suffices ∀ n, ∀ U V, Runs L U V → (∀ c, U c ≤ K c) → Deficient L U →
      census 1 1 U = n →
      ∃ J F, (∀ c, J c ≤ K c) ∧ Runs L J F ∧ Deficient L J ∧ Irreducible L J from
    this _ K M b (fun _ => Nat.le_refl _) loss rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U V r sub loss vol
    by_cases e : Irreducible L U
    · exact ⟨U,V,sub,r,loss,e⟩
    obtain ⟨J,F,a,b,t,l⟩ : ∃ J F, Runs L J F ∧ (∀ c, J c ≤ U c) ∧
        census 1 1 J < census 1 1 U ∧ Deficient L J := by
      apply Classical.byContradiction; intro no
      exact e (fun J F a b t l => no ⟨J,F,a,b,t,l⟩)
    exact ih _ (by omega : census 1 1 J < n) J F a (fun c => Nat.le_trans (b c) (sub c)) l rfl

private theorem below (f : Window d → Nat) (i : Fin d) (c : Window d) (u : Cut) :
    f (put c i u) ≤ allAt i f c := by
  obtain ⟨_,_,_,_,_,p⟩ := arrange (fun _ => 0) u
  rw [allAt,←p]
  omega

def remaining (M : Fin d → Window d → Nat) (W : Window d → Nat) (i : Fin d) (v : Window d) :=
  if allAt i W v = 0 then M i v else 0

def trim (L : List (Box d)) (K : Window d → Nat) (M : Fin d → Window d → Nat)
    (W : Window d → Nat) (v : Window d) :=
  if count L v = 0 then sumI (fun i => remaining M W i v)
  else if W v = 0 then K v else 0

theorem trim_runs (h : Double L) (r : Runs L K M) (W : Window d → Nat) :
    (∀ v, trim L K M W v ≤ K v) ∧ Runs L (trim L K M W) (remaining M W) := by
  let F (i : Fin d) (v : Window d) := if allAt i W v = 0 then M i v else 0
  let J (v : Window d) := if count L v = 0 then sumI (fun i => F i v)
    else if W v = 0 then K v else 0
  have part (v) : sumI (fun i => F i v) ≤ K v * emptyAt L v := by
    rw [←r.mark]
    apply sumI_mono; intro i; unfold F; split <;> omega
  have sub (v) : J v ≤ K v := by
    have := part v
    by_cases z : count L v = 0 <;> simp [J,z,emptyAt] at this ⊢ <;> first | omega | split <;> omega
  have kept : Runs L J F := by
    refine ⟨fun v => Nat.le_trans (sub v) (r.binary v),?_,?_⟩
    · intro v
      have := part v
      by_cases z : count L v = 0 <;> simp [J,z,emptyAt] at this ⊢ <;> omega
    intro i v n
    have e : allAt i W v = 0 := Classical.byContradiction fun t => by simp [F,t] at n
    have m : M i v ≠ 0 := by simpa only [F,e,ite_true] using n
    refine ⟨(r.stays i v m).1,fun u => ?_⟩
    have s := (r.stays i v m).2 u
    have a := below W i v u
    have q : W (put v i u) = 0 := by omega
    by_cases z : count L (put v i u) = 0
    · have c := r.own h _ z i
      have l := below (M i) i v (axis v i)
      rw [put_back] at l
      have b : F i (put v i u) = allAt i (M i) v := by
        rw [←show allAt i (M i) (put v i u) = allAt i (M i) v by
          simp only [allAt,sum4,sum3,put_twice],c]
        have t : allAt i W (put v i u) = 0 := by
          simpa only [allAt,sum4,sum3,put_twice] using e
        simp [F,t]
      have g := sumI_ge (fun j => F j (put v i u)) i
      have k := sub (put v i u)
      simp only [J,z,ite_true] at k ⊢
      omega
    simp [J,z,q,s]
  exact ⟨sub,kept⟩

/-- Delete x and just the holes whose assigned line passes through x. -/
theorem deletion (h : Double L) (r : Runs L K M) (mini : Irreducible L K)
    (x : Window d) (hx : K x = 1) :
    census 1 1 K + count L x ≤ subtotal K (count L) + occupied L x + degree M x := by
  obtain ⟨sub,kept⟩ := trim_runs h r (spike x)
  let F (i : Fin d) (v : Window d) := if allAt i (spike x) v = 0 then M i v else 0
  let J (v : Window d) := if count L v = 0 then sumI (fun i => F i v)
    else if spike x v = 0 then K v else 0
  change ∀ v, J v ≤ K v at sub
  change Runs L J F at kept
  have vanish : J x = 0 := by
    have off (i : Fin d) : F i x = 0 := by
      have a := below (spike x) i x (axis x i)
      rw [put_back,spike_eq] at a
      simp [F,show allAt i (spike x) x ≠ 0 by omega]
    simp [J,off,sumI_zero,spike_eq]
  have add (v) : J v + spike x v ≤ K v := by
    by_cases e : spike x v = 0
    · simpa only [e,Nat.add_zero] using sub v
    have := spike_pos _ _ e; subst v
    simp [hx,vanish,spike_eq]
  have strict : census 1 1 J < census 1 1 K := by
    have a := census_mono 1 1 add
    rw [census_add] at a
    have b := point_lower (spike x) x
    rw [spike_eq] at b; omega
  have cost (v) : J v * count L v + spike x v * count L v ≤ K v * count L v := by
    rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ (add v)
  have size (v) : K v ≤ J v + spike x v * occupied L v +
      sumI (fun i => M i v * allAt i (spike x) v) := by
    by_cases z : count L v = 0
    · have u := r.mark v
      simp only [emptyAt,z,ite_true,Nat.mul_one] at u
      simp only [J,z,ite_true,occupied,Nat.mul_zero,Nat.add_zero,←sumI_add]
      rw [←u]
      apply sumI_mono
      intro i
      unfold F
      split
      · omega
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < allAt i (spike x) v))
        (Nat.le_add_left _ _)
    by_cases e : spike x v = 0
    · simp [J,z,e]
    have := spike_pos _ _ e; subst v
    simp [hx,vanish,spike_eq,occupied,z]
  have hi := census_mono 1 1 size
  have lo := census_mono 1 1 cost
  rw [census_add,census_add,sample,sent] at hi
  rw [census_add,sample] at lo
  have ok := mini J F kept sub strict
  unfold Deficient subtotal at *
  omega

theorem core_law (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) :
    census 1 1 K = subtotal K (count L) + 1 ∧
      ∀ x, K x = 1 → count L x ≤ degree M x := by
  unfold Deficient at loss
  constructor
  · obtain ⟨z,hz,e⟩ : ∃ z, K z = 1 ∧ count L z = 0 := by
      apply Classical.byContradiction
      intro no
      apply Nat.not_le_of_lt loss
      apply census_mono; intro v
      have := r.binary v
      by_cases a : K v = 1
      · have : count L v ≠ 0 := fun t => no ⟨v,a,t⟩
        rw [a,Nat.one_mul]; omega
      rw [show K v = 0 by omega]; omega
    have := deletion h r mini z hz
    rw [r.hole h z e,hz] at this
    simp only [occupied,e,ite_true] at this; omega
  intro x hx
  have := deletion h r mini x hx
  unfold occupied at this; split at this <;> omega

end Ternary.Active.Refine.Foot
