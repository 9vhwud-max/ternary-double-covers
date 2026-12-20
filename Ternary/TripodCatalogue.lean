import Ternary.TripodGlobal

/-! A necessary global inventory of physical triples. All counts use
list order, so no factor of six is lost to permutations. -/
namespace Ternary.Active.Refine.Foot
open Chart Lower
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {M : Fin d → Window d → Nat} {x : Window d} {i : Fin d}

def shared (b c t : Box d) (j : Fin d) :=
  if axis b j = axis c j ∧ axis b j = axis t j then 1 else 0

def allowance : List (Box d) → Nat
  | [b,c,t] => 2^sumI (shared b c t)
  | _ => 0

noncomputable def spreadAxes (L : List (Box d)) (i : Fin d) (b c t : Box d) (j : Fin d) :=
  if shared b c t j = 0 then component L i j else 0

def multiplicity (s : Nat) : List (Box d) → Nat
  | [b,c,t] => min s (d - sumI (shared b c t)) - 4
  | _ => 0

def credit (s : Nat) (T : List (Box d)) := multiplicity s T * allowance T

/-- A necessary condition involving the three physical boxes alone
and the component of their triangle axis. No chosen lines enter. -/
def Eligible (L T : List (Box d)) : Prop :=
  T.Sublist L ∧ ∃ b c t i, T = [b,c,t] ∧
    5 ≤ sumI (spreadAxes L i b c t) ∧
    (∀ u, let n := edge (axis b i) u + edge (axis c i) u + edge (axis t i) u
          n = 0 ∨ n = 2) ∧
    (∀ j, i ≠ j → ∃ u, edge (axis b j) u = 1 ∧ edge (axis c j) u = 1 ∧ edge (axis t j) u = 1)

private theorem ones (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumI,ih,Nat.add_comm]

private theorem spread_size (L : List (Box d)) (i : Fin d) (b c t : Box d) :
    sumI (spreadAxes L i b c t) + sumI (shared b c t) ≤ d := by
  have a (j) : spreadAxes L i b c t j + shared b c t j ≤ 1 := by
    unfold spreadAxes
    split
    · rename_i z; rw [z]; unfold component; split <;> omega
    unfold shared; split <;> omega
  simpa only [sumI_add,ones] using sumI_mono a

private theorem geom (n : Nat) : 32*(n-4) ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n ≤ 4
    · rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with
        rfl|rfl|rfl|rfl|rfl <;> decide
    rw [Nat.pow_succ]; omega

theorem credit_bound (s : Nat) (T : List (Box d)) : 32*credit s T ≤ 2^d := by
  have test (b c t : Box d) : 32*credit s [b,c,t] ≤ 2^d := by
    let k := sumI (shared b c t)
    change 32*((min s (d-k)-4)*2^k) ≤ _
    by_cases h : d < k
    · rw [show min s (d-k)-4=0 by omega]; simp
    have q : 32*(min s (d-k)-4) ≤ 2^(d-k) := Nat.le_trans
      (Nat.mul_le_mul_left _ (by omega)) (geom (d-k))
    rw [←Nat.mul_assoc]
    have v := Nat.mul_le_mul_right (2^k) q
    rw [←Nat.pow_add, Nat.sub_add_cancel (by omega)] at v
    exact v
  match T with
  | [b,c,t] => exact test b c t
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [credit,multiplicity]

private theorem rich_info (h : Double L) (r : Runs L K M)
    (mass : ∀ v, K v = 1 → count L v = 0 ∨ count L v = 2) (p : rich M i x ≠ 0) :
    M i x ≠ 0 ∧ count L x = 0 ∧ TightLine L i x ∧ rich M i x = 1 := by
  have m : M i x ≠ 0 := by unfold rich at p; split at p <;> first | exact p | contradiction
  have z := (r.grid h).marked i x m
  have v := r.own h x z i
  refine ⟨m,z,r.triangle h mass (i:=i) (x:=x) (by rw [v]; exact m),?_⟩
  have := r.unit h i x
  unfold rich at *
  split at p
  · rename_i e; rw [ite_eq_left e]; omega
  contradiction

private theorem three_list {T : List (Box d)} (h : T.length = 3) : ∃ b c t, T = [b,c,t] := by
  cases T with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        cases l with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons u v => simp at h

theorem eligible (h : Double L) {s : Nat} (w : ∀ i, sumI (component L i) ≤ s) (r : Runs L K M)
    (mass : ∀ v, K v = 1 → count L v = 0 ∨ count L v = 2) (p : rich M i x ≠ 0) :
    Eligible L (carriers L i x) ∧ breadth M i x - 4 ≤ multiplicity s (carriers L i x) := by
  obtain ⟨m,z,a,_⟩ := rich_info h r mass p
  obtain ⟨b,c,t,e⟩ := three_list a.three
  have v : 5 ≤ breadth M i x := by unfold rich at p; split at p <;> first | assumption | contradiction
  have small : breadth M i x ≤ sumI (spreadAxes L i b c t) := by
    apply sumI_mono
    intro j
    by_cases q : seen M i j x = 0
    · omega
    have y : shared b c t j = 0 := by
      unfold shared
      split
      · rename_i same
        by_cases ij : i=j
        · subst j; exact False.elim ((a.sides e).1 same.1)
        obtain ⟨b',hb,c',hc,ne⟩ := contact h r mass m ij q
        have eq (u) (mu : u ∈ carriers L i x) : axis b j = axis u j := by
          rw [e] at mu
          rcases List.mem_cons.mp mu with rfl|mu
          · rfl
          rcases List.mem_cons.mp mu with rfl|mu
          · exact same.1
          rw [List.mem_singleton.mp mu]; exact same.2
        exact False.elim (ne ((eq b' hb).symm.trans (eq c' hc)))
      rfl
    rw [spreadAxes,ite_eq_left y]; exact seen_le r m j
  have z1 : breadth M i x ≤ s := Nat.le_trans (sumI_mono (seen_le r m)) (w i)
  have z2 := spread_size L i b c t
  refine ⟨⟨List.filter_sublist,b,c,t,i,e,Nat.le_trans v small,?_,?_⟩,?_⟩
  · intro u
    have q := a.mass u
    rw [profile,e] at q
    simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Nat.add_assoc] using q
  · intro j ij
    exact ⟨axis x j,transverse (L:=L) (by simp [e]) ij,
      transverse (L:=L) (by simp [e]) ij,transverse (L:=L) (by simp [e]) ij⟩
  rw [e,multiplicity]; omega

private noncomputable def tagged (L : List (Box d)) (M : Fin d → Window d → Nat)
    (T : List (Box d)) (i : Fin d) (x : Window d) := by
  classical
  exact if carriers L i x = T then rich M i x else 0

private theorem tagged_cap (h : Double L) (r : Runs L K M)
    (mass : ∀ v, K v = 1 → count L v = 0 ∨ count L v = 2)
    (T : List (Box d)) : sumI (fun i => census 1 1 (tagged L M T i)) ≤ allowance T := by
  classical
  have spec (i x) (p : tagged L M T i x ≠ 0) :
      count L x = 0 ∧ TightLine L i x ∧ carriers L i x = T ∧ tagged L M T i x = 1 := by
    unfold tagged at *
    split at p
    · rename_i e
      obtain ⟨_,z,a,m⟩ := rich_info h r mass p
      exact ⟨z,a,e,by rw [ite_eq_left e,m]⟩
    contradiction
  by_cases hit : ∃ i x, tagged L M T i x ≠ 0
  · obtain ⟨i,x,p⟩ := hit
    obtain ⟨z,a,eq,_⟩ := spec i x p
    obtain ⟨b,c,t,e⟩ := three_list a.three
    have k : T = [b,c,t] := eq.symm.trans e
    have capi : census 1 1 (tagged L M T i) ≤ allowance T := by
      have align : looseness i b c t = shared b c t := by
        funext j
        by_cases ij : i=j
        · subst j; simp [looseness,shared,(a.sides e).1]
        simp [looseness,shared,ij]
      have bnd (y) : tagged L M T i y ≤ 1 := by
        by_cases n : tagged L M T i y = 0
        · omega
        exact Nat.le_of_eq (spec i y n).2.2.2
      have u := triple_cap a z e _ bnd
        (fun y n => ⟨(spec i y n).1,(spec i y n).2.2.1.trans k⟩)
      rw [align] at u
      simpa only [k,allowance] using u
    have s (j) : census 1 1 (tagged L M T j) ≤ allowance T * (if j=i then 1 else 0) := by
      by_cases ji : j=i
      · simpa [ji] using capi
      have f (y) : tagged L M T j y = 0 := by
        apply Classical.byContradiction; intro n
        exact ji (same_axis a (eq.trans (spec j y n).2.2.1.symm)).symm
      rw [funext f,census_const,Nat.zero_mul]
      exact Nat.zero_le _
    simpa only [sumI_mul,sumI_delta,Nat.mul_one] using sumI_mono s
  have empty (i) (x) : tagged L M T i x = 0 := Classical.byContradiction fun n => hit ⟨i,x,n⟩
  have s (i) : census 1 1 (tagged L M T i) = 0 := by
    rw [funext (empty i),census_const,Nat.zero_mul]
  simp only [s,sumI_zero,Nat.zero_le]

theorem catalogue (h : Double L) {s : Nat} (w : ∀ i, sumI (component L i) ≤ s)
    (C : List (List (Box d))) (full : ∀ T, Eligible L T → T ∈ C) :
    6*4^d + 6*heavyMass L ≤ total C (credit s) + 6*(2^d*L.length) + 3*heavyLoad L := by
  classical
  obtain ⟨K,M,r,mass,p⟩ := global_gain h
  have f (i) (x) : gain M i x ≤
      total C (fun T => multiplicity s T * tagged L M T i x) := by
    by_cases n : rich M i x = 0
    · simp [gain,n]
    obtain ⟨e,cap⟩ := eligible h w r mass n
    obtain ⟨l,t,eq⟩ := List.append_of_mem (full _ e)
    rw [eq]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    have g : tagged L M (carriers L i x) i x = rich M i x := by simp [tagged]
    rw [g]; unfold gain
    have := Nat.mul_le_mul_right (rich M i x) cap
    omega
  have b (C : List (List (Box d))) (i) :
      census 1 1 (fun x => total C (fun T => multiplicity s T * tagged L M T i x)) =
        total C (fun T => multiplicity s T * census 1 1 (tagged L M T i)) := by
    induction C with
    | nil => simp [census_const]
    | cons a C ih => simp only [total_cons,census_add,ih,census_mul]
  have u := sumI_mono fun i => census_mono 1 1 (f i)
  simp only [b] at u
  rw [sumI_swap C (fun i T => multiplicity s T * census 1 1 (tagged L M T i))] at u
  simp only [sumI_mul] at u
  have q := Nat.le_trans u (total_le C _ (credit s) (fun T _ =>
    Nat.mul_le_mul_left _ (tagged_cap h r mass T)))
  omega

theorem weighted_count (h : Double L)
    (C : List (List (Box d))) (full : ∀ T, Eligible L T → T ∈ C) :
    192*4^d + 192*heavyMass L ≤
      2^d*C.length + 192*(2^d*L.length) + 96*heavyLoad L := by
  have w (i) : sumI (component L i) ≤ d := by
    apply Nat.le_trans _ (Nat.le_of_eq (ones d)); apply sumI_mono; intro j; unfold component; split <;> omega
  have b := total_le C _ _ (fun T _ => credit_bound d T)
  rw [total_scale,total_const] at b
  have a := catalogue h w C full
  omega

/-- Overcounting a catalogue does not invalidate the numerical bound. -/
theorem scarcity_free (h : Double L) (w : heavyLoad L ≤ 2*heavyMass L)
    (C : List (List (Box d))) (full : ∀ T, Eligible L T → T ∈ C) :
    192*2^d ≤ C.length + 192*L.length := by
  have a := weighted_count h C full
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (show 0<2 by decide))
  rw [Nat.mul_left_comm _ 192,← Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_add,Nat.mul_left_comm _ 192]
  omega

theorem scarcity (h : Double L) (w : ∀ i, sumI (component L i) ≤ 6)
    (C : List (List (Box d))) (full : ∀ T, Eligible L T → T ∈ C) :
    192*2^d ≤ C.length + 192*L.length :=
  scarcity_free h (load_ok w) C full

theorem few_triples (h : Double L) (w : ∀ i, sumI (component L i) ≤ 6)
    (C : List (List (Box d))) (full : ∀ T, Eligible L T → T ∈ C)
    (few : C.length < 192) : 2^d ≤ L.length := by
  have := scarcity h w C full
  omega

end Ternary.Active.Refine.Foot
