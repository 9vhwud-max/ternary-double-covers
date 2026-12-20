import Ternary.ActiveFiveReduction
import Ternary.ActiveFiveStep
import Ternary.IslandBudget

/-! Local modular lower bounds with arbitrary exterior weights. Removing an
unmarked axis transports both the clean-window hypothesis and invariance
of the weight on all marked axes. No binary-weight assumption is needed. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
variable {d r m : Nat} {L : List (Box d)} {K : Window d → Nat}

private theorem marked_le (a : Word Bool d) : marked a ≤ d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have := ih a.2
    rw [marked]; split <;> omega

private theorem full_fixed (a : Word Bool d) (sz : marked a = d)
    (fix : ∀ i, axis a i = true → ∀ x u, K (put x i u) = K x)
    (x y : Window d) : K x = K y := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have := marked_le a.2
    have h : a.1 = true ∧ marked a.2 = n := by
      rw [marked] at sz
      split at sz
      · exact ⟨by assumption,by omega⟩
      omega
    exact (fix 0 h.1 x y.1).symm.trans (ih (K:=fun c => K (y.1,c)) a.2 h.2
      (fun i e c u => fix i.succ e (y.1,c) u) x.2 y.2)

private theorem ext_zero (c : Window d) (u : Cut) : extendAt c 0 u = (u,c) := by
  cases d <;> rfl

/-- The drop-mask induction, retaining the embedding of the marked axes. -/
private theorem drop_fixed (a : Word Bool (d+1)) (sz : marked a < d+1) :
    ∃ (i : Fin (d+1)) (q : Word Bool d), marked q = marked a ∧
      (∀ c u, matchesMask q c → matchesMask a (extendAt c i u)) ∧
      (∀ j, axis q j = true → ∃ k, axis a k = true ∧
        ∀ (c : Window d) u v, extendAt (put c j v) i u = put (extendAt c i u) k v) := by
  induction d with
  | zero =>
    obtain ⟨i,q,e,t⟩ := drop_mask a sz
    exact ⟨i,q,e,t,fun j => Fin.elim0 j⟩
  | succ n ih =>
    cases h : a.1 with
    | false =>
      refine ⟨0,a.2,by simp [marked,h],?_,?_⟩
      · intro c u hc i
        rw [ext_zero]
        cases i using Fin.cases with
        | zero => change a.1 = true → _; simp [h]
        | succ i => exact hc i
      intro j e
      exact ⟨j.succ,e,fun _ _ _ => rfl⟩
    | true =>
      have hn : marked a.2 < n+1 := by rw [marked,h,ite_eq_left rfl] at sz; omega
      obtain ⟨i,q,e,t,b⟩ := ih a.2 hn
      refine ⟨i.succ,(a.1,q),by simp [marked,e],?_,?_⟩
      · intro c u hc j
        cases j using Fin.cases with
        | zero => exact hc 0
        | succ j => exact t c.2 u (fun k => hc k.succ) j
      intro j p
      cases j using Fin.cases with
      | zero => exact ⟨0,h,fun _ _ _ => rfl⟩
      | succ j =>
        obtain ⟨k,g,r⟩ := b j p
        exact ⟨k.succ,g,fun c u v => congrArg (fun z => (c.1,z)) (r c.2 u v)⟩

private theorem split_census (i : Fin (d+1)) (f : Window (d+1) → Nat) :
    census 1 1 f = sum4 (fun u => census 1 1 (fun c : Window d => f (extendAt c i u))) := by
  induction d with
  | zero =>
    rw [show i = 0 by omega]; simp only [census,sum4,sum3,Nat.one_mul]; rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [census]
      simp only [sum4,sum3,ext_zero,Nat.one_mul,census_add]
    | succ i =>
      rw [census,ih i]
      rfl

private theorem full_mask (price : ∀ l : List (Box d), Modular l → m ≤ l.length)
    (mask : Word Bool d) (sz : marked mask = d)
    (fixed : ∀ i, axis mask i = true → ∀ x u, K (put x i u) = K x)
    (good : ∀ x, K x ≠ 0 → matchesMask mask x → count L x % 4 = 2) :
    m * census 1 1 K ≤ 2^d * subtotal K (count L) := by
  by_cases p : ∃ v, K v ≠ 0
  · obtain ⟨v,z⟩ := p
    have f : K = fun _ => K v := funext fun x => full_fixed mask sz fixed x v
    have a := price L (modular_of_mask mask (fun x => good x (by rw [full_fixed mask sz fixed x v]; exact z)))
    unfold subtotal
    rw [f,census_const,census_mul,census_count]
    change m * (K v * 4^d) ≤ _
    rw [Nat.mul_left_comm (2^d) (K v),←Nat.mul_assoc (2^d),←Nat.mul_pow,
      Nat.mul_left_comm m (K v),Nat.mul_comm m]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
  have zero (x) : K x = 0 := Classical.byContradiction fun n => p ⟨x,n⟩
  rw [funext zero,census_const,Nat.zero_mul,Nat.mul_zero]
  omega

theorem local_mask (price : ∀ l : List (Box r), Modular l → m ≤ l.length)
    (mask : Word Bool d) (sz : marked mask = r)
    (fixed : ∀ i, axis mask i = true → ∀ x u, K (put x i u) = K x)
    (good : ∀ x, K x ≠ 0 → matchesMask mask x → count L x % 4 = 2) :
    m * census 1 1 K ≤ 2^r * subtotal K (count L) := by
  induction d with
  | zero =>
    have hr : r = 0 := sz.symm
    rw [hr] at price sz ⊢
    exact full_mask price mask sz fixed good
  | succ n ih =>
    by_cases hr : r = n+1
    · rw [hr] at price sz ⊢
      exact full_mask price mask sz fixed good
    have lim := marked_le mask
    obtain ⟨i,q,e,t,b⟩ := drop_fixed mask (by omega)
    have bound (u : Cut) :
        m * census 1 1 (fun c : Window n => K (extendAt c i u)) ≤
        2^r * census 1 1 (fun c : Window n => K (extendAt c i u) * count L (extendAt c i u)) := by
      have f (j) (hj : axis q j = true) (c : Window n) (v) :
          K (extendAt (put c j v) i u) = K (extendAt c i u) := by
        obtain ⟨k,g,r⟩ := b j hj
        rw [r,fixed k g]
      have p (c) (nz : K (extendAt c i u) ≠ 0) (hc : matchesMask q c) :
          count (oddSlice L i u) c % 4 = 2 := by
        rw [oddSlice_count]; exact good _ nz (t c u hc)
      simpa only [subtotal,oddSlice_count] using
        ih (L:=oddSlice L i u) (K:=fun c => K (extendAt c i u)) q (e.trans sz) f p
    unfold subtotal
    rw [split_census i K,split_census i (fun c => K c * count L c)]
    simp only [sum4,sum3,Nat.mul_add]
    exact Nat.add_le_add (bound none) (Nat.add_le_add
      (Nat.add_le_add (bound (some 0)) (bound (some 1))) (bound (some 2)))

theorem local_five (mask : Word Bool d) (sz : marked mask = 5)
    (fixed : ∀ i, axis mask i = true → ∀ x u, K (put x i u) = K x)
    (good : ∀ x, K x ≠ 0 → matchesMask mask x → count L x % 4 = 2) :
    39 * census 1 1 K ≤ 2^5 * subtotal K (count L) :=
  local_mask (fun _ => Modular.five) mask sz fixed good

end Ternary.Active.Refine.Cascade
