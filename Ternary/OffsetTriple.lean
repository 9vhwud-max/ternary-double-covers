import Ternary.OffsetTriplePay

/-! A global catalogue of pure triangles. The covering catalogue may be
an overestimate, but every charged triple must occur as a subsequence in
the original order. -/
namespace Ternary.Active.Refine.Foot.Offset
open Chart Lower
variable {d : Nat} {L : List (Box d)} {T : List (Box d)} {i : Fin d}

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

private theorem capped (e : Invoice L T i) : allowance T = credit 5 T := by
  obtain ⟨_,b,c,t,rfl,h,_⟩ := e
  have a := spread_size L i b c t
  rw [credit,multiplicity,show min 5 (d - sumI (shared b c t)) - 4 = 1 by omega,Nat.one_mul]

noncomputable def tagged (L T : List (Box d)) (i : Fin d) (x : Window d) := by
  classical
  exact if carriers L i x = T ∧ pure L i x ∧ 0 < actual L i x then 1 else 0

theorem tagged_cap (h : Double L) (w : Five L) (T : List (Box d)) :
    sumI (fun i => census 1 1 (tagged L T i)) ≤ credit 5 T := by
  classical
  have info (i x) (p : tagged L T i x ≠ 0) : Invoice L (carriers L i x) i := by
    unfold tagged at p
    split at p
    · rename_i e; exact invoice h w e.2.1 e.2.2
    contradiction
  have spec (i x) (p : tagged L T i x ≠ 0) :
      count L x = 0 ∧ TightLine L i x ∧ carriers L i x = T ∧ tagged L T i x = 1 := by
    unfold tagged at *
    split at p
    · rename_i e
      exact ⟨e.2.1.1.2.1,tight_line e.2.1,e.1,ite_eq_left e⟩
    contradiction
  by_cases hit : ∃ i x, tagged L T i x ≠ 0
  · obtain ⟨i,x,p⟩ := hit
    obtain ⟨z,a,eq,_⟩ := spec i x p
    obtain ⟨b,c,t,e⟩ := three_list a.three
    have k : T = [b,c,t] := eq.symm.trans e
    have capi : census 1 1 (tagged L T i) ≤ allowance T := by
      have align : looseness i b c t = shared b c t := by
        funext j
        by_cases ij : i=j
        · subst j; simp [looseness,shared,(a.sides e).1]
        simp [looseness,shared,ij]
      have bnd (y) : tagged L T i y ≤ 1 := by
        by_cases n : tagged L T i y = 0
        · omega
        exact Nat.le_of_eq (spec i y n).2.2.2
      have u := triple_cap a z e _ bnd
        (fun y n => ⟨(spec i y n).1,(spec i y n).2.2.1.trans k⟩)
      rw [align] at u
      simpa only [k,allowance] using u
    have s (j) : census 1 1 (tagged L T j) ≤ allowance T * (if j=i then 1 else 0) := by
      by_cases ji : j=i
      · simpa [ji] using capi
      have f (y) : tagged L T j y = 0 := by
        apply Classical.byContradiction; intro n
        exact ji (same_axis a (eq.trans (spec j y n).2.2.1.symm)).symm
      rw [funext f,census_const,Nat.zero_mul]
      exact Nat.zero_le _
    have sub : sumI (fun i => census 1 1 (tagged L T i)) ≤ allowance T := by
      simpa only [sumI_mul,sumI_delta,Nat.mul_one] using sumI_mono s
    have v := info i x p
    rw [eq] at v
    rw [capped v] at sub
    exact sub
  have empty (i) (x) : tagged L T i x = 0 := Classical.byContradiction fun n => hit ⟨i,x,n⟩
  have s (i) : census 1 1 (tagged L T i) = 0 := by
    rw [funext (empty i),census_const,Nat.zero_mul]
  simp only [s,sumI_zero,Nat.zero_le]


def Quoted (L : List (Box d)) (C : List (List (Box d))) (q : List (Box d) → Nat) :=
  ∀ T i, Invoice L T i → T ∈ C ∧ rate L T i ≤ q T

theorem cap (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (full : Quoted L C q) :
    pureCost L ≤ total C (fun T => q T * credit 5 T) := by
  classical
  have f (i) (x) : pureBill L i x ≤ total C (fun T => q T * tagged L T i x) := by
    by_cases n : pure L i x
    · rw [pureBill,ite_eq_left n]
      by_cases e : 0 < actual L i x
      · obtain ⟨m,b⟩ := full _ _ (invoice h w n e)
        obtain ⟨l,t,eq⟩ := List.append_of_mem m
        rw [eq]
        simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        have g : tagged L (carriers L i x) i x = 1 := by simp [tagged,n,e]
        rw [g,Nat.mul_one]
        have := rate_bound h w n
        omega
      omega
    simp [pureBill,n]
  have b (C : List (List (Box d))) (i) :
      census 1 1 (fun x => total C (fun T => q T * tagged L T i x)) =
        total C (fun T => q T * census 1 1 (tagged L T i)) := by
    induction C with
    | nil => simp [census_const]
    | cons a C ih => simp only [total_cons,census_add,ih,census_mul]
  have u := sumI_mono fun i => census_mono 1 1 (f i)
  simp only [b] at u
  rw [sumI_swap C (fun i T => q T * census 1 1 (tagged L T i))] at u
  simp only [sumI_mul] at u
  have bound := Nat.le_trans u (total_le C _ (fun T => q T * credit 5 T) (fun T _ =>
    Nat.mul_le_mul_left _ (tagged_cap h w T)))
  unfold pureCost; rw [census_sumI 1 1 (pureBill L)]; exact bound

theorem catalogue (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (full : Quoted L C q) :
    540*4^d + 106*census 1 1 (single L) + 324*census 1 1 (idle L) ≤
      540*(2^d * L.length) + 9*total C (fun T => q T * credit 5 T) := by
  have := cap h w C q full
  have := compensation h w
  omega

theorem priced (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (full : Quoted L C q) :
    17280*4^d + 3392*census 1 1 (single L) + 10368*census 1 1 (idle L) ≤
      17280*(2^d * L.length) + 9*(2^d*total C q) := by
  have b (T : List (Box d)) : 32*(q T * credit 5 T) ≤ 2^d*q T := by
    rw [Nat.mul_left_comm,Nat.mul_comm (2^d)]
    exact Nat.mul_le_mul_left _ (credit_bound 5 T)
  have u := total_le C _ _ (fun T _ => b T)
  rw [total_scale,total_scale] at u
  have := catalogue h w C q full
  omega

theorem scarcity (h : Double L) (w : Five L) (C : List (List (Box d)))
    (full : ∀ T i, Invoice L T i → T ∈ C) :
    192*2^d ≤ C.length + 192*L.length := by
  have z : Quoted L C (fun _ => 10) :=
    fun T i e => ⟨full T i e, Nat.min_le_left _ _⟩
  have b := priced h w C _ z
  rw [total_const,Nat.mul_left_comm (2^d) 10] at b
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (show 0<2 by decide))
  rw [Nat.mul_left_comm _ 192,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_add,Nat.mul_left_comm _ 192]
  omega

end Ternary.Active.Refine.Foot.Offset
