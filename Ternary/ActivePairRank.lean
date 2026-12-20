import Ternary.ActiveRank

/-!
# Splitting the routing weight between tied projections

Ranks need only be nondecreasing along arrows. There is no bound on the
size of a rank. Odd lines have at most one zero, and a competitor absent
at that zero can appear at most twice on its other three positions.
-/
namespace Ternary.Active
open Lower Chart
variable {d : Nat} {L : List (Box d)} {r : Fin d → Nat} {k a b : Nat}

def selected (L : List (Box d)) (r : Fin d → Nat) (i : Fin d) (c : Window d) : Prop :=
  field L i c % 2 = 1 ∧ ∀ j, field L j c % 2 = 1 → r i ≤ r j

private def tie (L : List (Box d)) (r : Fin d → Nat) (i : Fin d) (c : Window d)
    (j : Fin d) := if r j = r i then field L j c % 2 else 0

def many (L : List (Box d)) (r : Fin d → Nat) (i : Fin d) (c : Window d) :=
  sumI (tie L r i c)

noncomputable def newPeer (L : List (Box d)) (r : Fin d → Nat)
    (i : Fin d) (c : Window d) (j : Fin d) : Nat := by
  classical
  exact if r j = r i ∧ field L j c % 2 = 0 ∧ ∃ v, field L j (put c i v) % 2 = 1
        then 1 else 0

/-- A rank can be arbitrarily wide; only new ties on lines through zeros count. -/
structure Stratified (L : List (Box d)) (r : Fin d → Nat) (k : Nat) : Prop where
  order : ∀ i j, changes L i j → r i ≤ r j
  width : ∀ c i, selected L r i c → count L c = 0 →
    sumI (newPeer L r i c) ≤ k * many L r i c

private def scale : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*scale n

private theorem scale_pos (n : Nat) : 0 < scale n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega : 0<n+1) ih

private theorem dvd_scale {n : Nat} (hn : 0 < n) (hu : n ≤ d) : n ∣ scale d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [scale]
    by_cases he : n=d+1
    · rw [he]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

private noncomputable def splitPay (L : List (Box d)) (r : Fin d → Nat) (i : Fin d)
    (c : Window d) : Nat := by
  classical
  exact if selected L r i c then scale d / many L r i c else 0

private noncomputable def rest (L : List (Box d)) (c : Window d) : Nat := by
  classical
  exact if ∃ i, field L i c % 2 = 1 then 0 else scale d

private theorem keep_min (hr : Stratified L r k) (c : Window d) (i : Fin d)
    (hi : selected L r i c) (u : Cut) : selected L r i (put c i u) := by
  refine ⟨by rw [field_self]; exact hi.1,?_⟩
  intro j hj
  by_cases h : field L j c % 2 = 1
  · exact hi.2 j h
  exact hr.order i j ⟨c,u,hi.1,by omega⟩

private theorem size (c : Window d) (i : Fin d)
    (hi : selected L r i c) : 1 ≤ many L r i c ∧ many L r i c ≤ d := by
  constructor
  · have := sumI_ge (tie L r i c) i
    exact Nat.le_trans (by simp [tie,hi.1]) this
  · have card (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
      induction n with
      | zero => rfl
      | succ n ih => simp [sumI, ih, Nat.add_comm]
    apply Nat.le_trans _ (Nat.le_of_eq (card d))
    apply sumI_mono; intro j
    unfold tie; split <;> omega

private theorem total_split (L : List (Box d)) (r : Fin d → Nat) (c : Window d) :
    rest L c + sumI (fun i => splitPay L r i c) = scale d := by
  classical
  by_cases h : ∃ i, field L i c % 2 = 1
  · obtain ⟨i,hi⟩ := choose_first r c h
    have he : selected L r i c := ⟨hi.1,fun j hj => by have := hi.2 j hj; omega⟩
    have eq : (fun j => splitPay L r j c) =
        (fun j => (scale d / many L r i c) * tie L r i c j) := by
      funext j
      by_cases hj : selected L r j c
      · have e : r j = r i := Nat.le_antisymm (hj.2 i he.1) (he.2 j hj.1)
        have heq : tie L r j c = tie L r i c := by funext t; simp [tie,e]
        simp [splitPay,hj,many,heq,tie,e,hj.1]
      have hz : tie L r i c j = 0 := by
        unfold tie; split
        · next e =>
          have : field L j c % 2 ≠ 1 := fun hq => hj ⟨hq,fun t ht => by rw [e]; exact he.2 t ht⟩
          omega
        · rfl
      simp [splitPay,hj,hz]
    rw [eq,sumI_mul,show rest L c = 0 by simp [rest,h],Nat.zero_add]
    change scale d / many L r i c * many L r i c = scale d
    have hs := size c i he
    exact Nat.div_mul_cancel (dvd_scale hs.1 hs.2)
  have hz : (fun j => splitPay L r j c) = (fun _ => 0) := by
    funext j
    have hj : ¬selected L r j c := fun he => h ⟨j,he.1⟩
    simp [splitPay,hj]
  rw [hz,sumI_zero]; simp [rest,h]

theorem of_width (ho : ∀ i j, changes L i j → r i ≤ r j)
    (hw : ∀ i, sumI (fun j => if r j = r i then 1 else 0) ≤ k+1) : Stratified L r k := by
  classical
  refine ⟨ho,?_⟩
  intro c i hi _
  have hs := size c i hi
  have h (j : Fin d) : newPeer L r i c j + (if j=i then 1 else 0) ≤
      (if r j = r i then 1 else 0) := by
    by_cases e : j=i
    · subst j; simp [newPeer,hi.1]
    simp only [newPeer,ite_eq_right e]
    split <;> split <;> grind
  have s := sumI_mono h
  rw [sumI_add,sumI_delta] at s
  have := hw i
  exact Nat.le_trans (by omega : sumI (newPeer L r i c) ≤ k)
    (Nat.le_mul_of_pos_right k hs.1)

private theorem competitor (c : Window d) (i : Fin d) :
    allAt i (many L r i) c ≤ 4*many L r i c + 2*sumI (newPeer L r i c) := by
  classical
  have row (j : Fin d) : allAt i (fun w => tie L r i w j) c ≤
      4*tie L r i c j + 2*newPeer L r i c j := by
    by_cases e : r j = r i
    · simp only [allAt,sum4,sum3,tie,e,ite_true]
      by_cases ij : j=i
      · subst j; simp only [field_self]; omega
      by_cases h : ∃ v, field L j (put c i v) % 2 = 1
      · simp only [newPeer,e,h,and_true,true_and]
        split
        · next zero =>
          have hs := field_line L c j i ij
          simp only [sum3] at hs
          have hp : field L j (put c i (axis c i)) % 2 = 0 := by rw [put_back,zero]
          cases hh : axis c i with
          | none => rw [hh] at hp; omega
          | some t =>
            rw [hh] at hp
            rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with e|e|e <;> subst t <;> omega
        · omega
      have hz (v) : field L j (put c i v) % 2 = 0 := by
        have : field L j (put c i v) % 2 ≠ 1 := fun e => h ⟨v,e⟩
        omega
      simp only [hz]; omega
    · simp [allAt,sum4,sum3,tie,e]
  have h := sumI_mono row
  rw [sumI_add,sumI_mul,sumI_mul] at h
  simpa only [allAt,sum4,sum3,sumI_add,many] using h


private theorem mixed {p q x y D : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ep : x*p=D) (eq : y*q=D) : 2*D ≤ x*q+y*p := by
  rcases Nat.le_total p q with le|le
  · have yx := Nat.le_of_mul_le_mul_right
      (show y*p ≤ x*p from Nat.le_trans (Nat.mul_le_mul_left y le) (by omega)) hp
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le yx
    rw [hu,Nat.add_mul] at ep ⊢
    have := Nat.mul_le_mul_left u le
    omega
  · have xy := Nat.le_of_mul_le_mul_right
      (show x*q ≤ y*q from Nat.le_trans (Nat.mul_le_mul_left x le) (by omega)) hq
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le xy
    rw [hu,Nat.add_mul] at eq ⊢
    have := Nat.mul_le_mul_left u le
    omega

private theorem harmonic {p q v x y z w t D : Nat}
    (ht : 1 ≤ t) (hp : 1 ≤ p) (hq : 1 ≤ q) (hv : 1 ≤ v)
    (et : w*t=D) (ep : x*p=D) (eq : y*q=D) (ev : z*v=D)
    (cap : p+q+v ≤ (3+2*k)*t) :
    9*(w+x+y+z) ≤ (6+k)*(2*x+2*y+2*z) := by
  have h1 := mixed hp hq ep eq
  have h2 := mixed hp hv ep ev
  have h3 := mixed hq hv eq ev
  have hlo : 9*D ≤ (x+y+z)*(p+q+v) := by
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  have hm : 9*w ≤ (x+y+z)*(3+2*k) := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [Nat.mul_assoc,et,Nat.mul_assoc]
    exact Nat.le_trans hlo (Nat.mul_le_mul_left _ cap)
  rw [Nat.mul_comm (x+y+z)] at hm
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm k 2] at hm ⊢
  omega

private theorem zero_line (N W T : Cut → Nat) (D k : Nat)
    (nt : ∀ u, 1 ≤ T u ∧ W u*T u=D)
    (pos : ∀ u, 2*N u ≤ sum4 N ∧ N u % 2 = 0)
    (hm : sum4 N % 4 = 2)
    (cap : ∀ u, N u = 0 → sum4 T ≤ 4*T u+2*(k*T u)) :
    9*sum4 W ≤ (6+k)*sum4 (fun v => N v * W v) := by
  let a : Cut := none
  let b : Cut := some 0
  let c : Cut := some 1
  let f : Cut := some 2
  have p := pos a
  have q := pos b
  have v := pos c
  have t := pos f
  change 2*N a ≤ N a + (N b + N c + N f) ∧ _ at p
  change 2*N b ≤ N a + (N b + N c + N f) ∧ _ at q
  change 2*N c ≤ N a + (N b + N c + N f) ∧ _ at v
  change 2*N f ≤ N a + (N b + N c + N f) ∧ _ at t
  change (N a + (N b + N c + N f)) % 4 = 2 at hm
  change 9*(W a + (W b + W c + W f)) ≤
    (6+k)*(N a*W a+(N b*W b+N c*W c+N f*W f))
  have lower (u : Cut) (hu : N u ≠ 0) : 2*W u ≤ N u * W u := by
    have := (pos u).2
    exact Nat.mul_le_mul_right _ (by omega)
  have sufficient (u x y z : Cut) (hu : N u = 0)
      (he : T u + T x + T y + T z = sum4 T) :
      9*(W u+W x+W y+W z) ≤ (6+k)*(2*W x+2*W y+2*W z) := by
    have hh := cap u hu
    apply harmonic (nt u).1 (nt x).1 (nt y).1 (nt z).1
      (nt u).2 (nt x).2 (nt y).2 (nt z).2
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have eq : sum4 T = T a + (T b + T c + T f) := rfl
  by_cases ha : N a = 0
  · have hh := sufficient a b c f ha (by omega)
    have := lower b (by omega)
    have := lower c (by omega)
    have := lower f (by omega)
    apply Nat.le_trans (Nat.le_trans (by omega) hh)
    apply Nat.mul_le_mul_left; omega
  have := lower a ha
  by_cases hb : N b = 0
  · have hh := sufficient b a c f hb (by omega)
    have := lower c (by omega)
    have := lower f (by omega)
    apply Nat.le_trans (Nat.le_trans (by omega) hh)
    apply Nat.mul_le_mul_left; omega
  have := lower b hb
  by_cases hc : N c = 0
  · have hh := sufficient c a b f hc (by omega)
    have := lower f (by omega)
    apply Nat.le_trans (Nat.le_trans (by omega) hh)
    apply Nat.mul_le_mul_left; omega
  have := lower c hc
  by_cases hf : N f = 0
  · have hh := sufficient f a b c hf (by omega)
    apply Nat.le_trans (Nat.le_trans (by omega) hh)
    apply Nat.mul_le_mul_left; omega
  have := lower f hf
  rw [Nat.add_mul 6]
  omega


private theorem on_stratum (h : Double L) (hr : Stratified L r k) (i : Fin d)
    (c : Window d) : 9*allAt i (splitPay L r i) c ≤
    (6+k)*allAt i (fun w => count L w * splitPay L r i w) c := by
  classical
  by_cases hi : selected L r i c
  · have odd := line_carry L c i
    rw [hi.1] at odd
    have hc (u : Cut) : count L (put c i u) % 4 + 2*carry L (put c i u) = 2 :=
      carry_formula h _
    have hmod : allAt i (count L) c % 4 = 2 := by
      have := hc none
      have := hc (some 0)
      have := hc (some 1)
      have := hc (some 2)
      simp only [allAt,sum4,sum3] at *
      omega
    refine zero_line (fun u => count L (put c i u)) (fun u => splitPay L r i (put c i u))
      (fun u => many L r i (put c i u)) (scale d) k ?_ (on_line h i c) hmod ?_
    · intro u
      have hu := keep_min hr c i hi u
      have hh := size (put c i u) i hu
      exact ⟨hh.1,by rw [splitPay,ite_eq_left hu]; exact Nat.div_mul_cancel (dvd_scale hh.1 hh.2)⟩
    intro u hz
    have he := competitor (L:=L) (r:=r) (put c i u) i
    have hw := hr.width _ i (keep_min hr c i hi u) hz
    simp only [allAt,sum4,sum3,put_twice] at he ⊢
    omega
  have no (u : Cut) : ¬selected L r i (put c i u) := by
    intro hu
    apply hi
    simpa only [put_twice,put_back] using keep_min hr _ i hu (axis c i)
  simp [allAt,sum4,sum3,splitPay,no]

private theorem on_rest (h : Double L) (k : Nat) (c : Window d) :
    9*rest L c ≤ (6+k)*(count L c * rest L c) := by
  classical
  by_cases he : ∃ i, field L i c % 2 = 1
  · simp [rest,he]
  have hc : count L c % 4 + 2*carry L c = 2 := carry_formula h _
  rw [no_field c he] at hc
  have := Nat.mul_le_mul_right (rest L c) (by omega : 2 ≤ count L c)
  rw [Nat.add_mul 6]
  omega

/-- Fractional routing. In particular, with at most three new ties per
existing tie on each selected zero line we recover the conjectured bound. -/
theorem stratified_bound (h : Double L) (hr : Stratified L r k) :
    9 * 2^d ≤ (6+k)*L.length := by
  let P := splitPay L r
  let Q (i : Fin d) (c : Window d) := count L c * P i c
  have row (i : Fin d) : 9 * census 1 1 (P i) ≤ (6+k) * census 1 1 (Q i) := by
    have hs := census_mono 1 1 (on_stratum h hr i)
    rw [census_mul,census_mul,average,average,Nat.mul_left_comm 9,
      Nat.mul_left_comm (6+k)] at hs
    exact Nat.le_of_mul_le_mul_left hs (by decide)
  have whole := sumI_mono row
  rw [sumI_mul,sumI_mul,← census_sumI 1 1 P,← census_sumI 1 1 Q] at whole
  have extra := census_mono 1 1 (on_rest h k)
  rw [census_mul,census_mul] at extra
  have hs := Nat.add_le_add extra whole
  rw [← Nat.mul_add,← Nat.mul_add,← census_add,← census_add] at hs
  have he : (fun c => rest L c + sumI (fun i => P i c)) = (fun _ => scale d) := by
    funext c; exact total_split L r c
  have he' : (fun c => count L c * rest L c + sumI (fun i => Q i c)) =
      (fun c => scale d * count L c) := by
    funext c
    unfold Q
    rw [sumI_mul,← Nat.mul_add,total_split,Nat.mul_comm]
  rw [he,he',census_const,census_mul,census_count,
    Nat.mul_left_comm 9,Nat.mul_left_comm (6+k)] at hs
  have ht := Nat.le_of_mul_le_mul_left hs (scale_pos d)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (show 0<2 by decide))
  rw [Nat.mul_left_comm (2^d) 9,← Nat.mul_pow,Nat.mul_left_comm (2^d) (6+k)]
  exact ht

theorem three_new (h : Double L) (hr : Stratified L r 3) : 2^d ≤ L.length :=
  Nat.le_of_mul_le_mul_left (stratified_bound h hr) (by decide : 0 < 9)


private noncomputable def seen (L : List (Box d)) (i j : Fin d) : Nat := by
  classical
  exact if Path L j i then 1 else 0

noncomputable def depth (L : List (Box d)) (i : Fin d) := sumI (seen L i)

theorem depth_le (i j : Fin d) (h : changes L i j) : depth L i ≤ depth L j := by
  classical
  apply sumI_mono
  intro t
  by_cases e : Path L t i
  · simp [seen,e,Path.step e h]
  · simp [seen,e]

theorem depth_tie (i j : Fin d) (h : changes L i j) (he : depth L j = depth L i) :
    Path L j i := by
  classical
  by_cases e : Path L j i
  · exact e
  have hs := sumI_mono (fun k => show seen L i k + (if k=j then 1 else 0) ≤ seen L j k by
    by_cases hk : k=j
    · subst k; simp [seen,e,Path.nil]
    rw [ite_eq_right hk,Nat.add_zero]
    by_cases p : Path L k i
    · simp [seen,p,Path.step p h]
    · simp [seen,p])
  rw [sumI_add,sumI_delta] at hs
  unfold depth at he
  omega

/-- Competitors newly appearing on a single line, able to reach its original axis. -/
noncomputable def returning (L : List (Box d)) (i : Fin d) (c : Window d)
    (j : Fin d) : Nat := by
  classical
  exact if Path L j i ∧ field L j c % 2 = 0 ∧ ∃ v, field L j (put c i v) % 2 = 1
        then 1 else 0

theorem of_returning (hw : ∀ c i, selected L (depth L) i c → count L c = 0 →
    sumI (returning L i c) ≤ k * many L (depth L) i c) :
    Stratified L (depth L) k := by
  classical
  refine ⟨depth_le,?_⟩
  intro c i hi hz
  apply Nat.le_trans _ (hw c i hi hz)
  apply sumI_mono
  intro j
  unfold newPeer
  split
  · next h =>
    obtain ⟨he,hj,u,hu⟩ := h
    have hp := depth_tie i j (L:=L) ⟨c,u,hi.1,by omega⟩ he
    exact Nat.le_of_eq (Eq.symm (ite_eq_left ⟨hp,hj,u,hu⟩))
  · exact Nat.zero_le _

theorem branching_required (h : Double L) (small : L.length < 2^d) :
    ∃ c i, selected L (depth L) i c ∧ count L c = 0 ∧
      3 * many L (depth L) i c < sumI (returning L i c) := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt small
  apply three_new h (of_returning _)
  intro c i hi hz
  exact Nat.le_of_not_lt (fun lt => no ⟨c,i,hi,hz,lt⟩)

noncomputable def component (L : List (Box d)) (i j : Fin d) : Nat := by
  classical
  exact if Path L i j ∧ Path L j i then 1 else 0

theorem scc_bound (h : Double L) (hw : ∀ i, sumI (component L i) ≤ k+1) :
    9 * 2^d ≤ (6+k) * L.length := by
  classical
  apply stratified_bound h (of_returning _)
  intro c i hi _
  have p (j : Fin d) : returning L i c j + (if j=i then 1 else 0) ≤ component L i j := by
    by_cases e : j=i
    · subst j; simp [returning,component,Path.nil,hi.1]
    rw [ite_eq_right e,Nat.add_zero]
    unfold returning
    split
    · next h =>
      obtain ⟨hp,hj,u,hu⟩ := h
      have hq : Path L i j := Path.step (.nil i) ⟨c,u,hi.1,by omega⟩
      simp [component,hp,hq]
    · exact Nat.zero_le _
  have hs := sumI_mono p
  rw [sumI_add,sumI_delta] at hs
  have := hw i
  exact Nat.le_trans (by omega : sumI (returning L i c) ≤ k)
    (Nat.le_mul_of_pos_right k (size c i hi).1)

theorem small_components (h : Double L) (hw : ∀ i, sumI (component L i) ≤ 4) :
    2^d ≤ L.length :=
  Nat.le_of_mul_le_mul_left (scc_bound (k:=3) h hw) (by decide : 0 < 9)

end Ternary.Active
