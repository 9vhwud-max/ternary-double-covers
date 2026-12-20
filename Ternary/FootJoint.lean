import Ternary.FootFinite

/-! Summing simultaneous constraints on pairs in the projected list. -/
namespace Ternary.Active.Refine.Foot
open Chart Lower SupportCode
variable {B : List (Box 5)} {J : Window 5 → Nat}

noncomputable def beacon (B : List (Box 5)) (J : Window 5 → Nat)
    (i : Fin 5) (x : Window 5) : Nat := by
  classical
  exact if Triangle B J x i then J x * emptyAt B x else 0

def payPair (B : List (Box 5)) (J : Window 5 → Nat) (i : Fin 5) (x : Window 5) :=
  J x * total B (fun b => total B (fun c =>
    (oddHit x b * oddHit x c) * (if axis b i = axis c i then 0 else 1)))

def Distances (B : List (Box 5)) (J : Window 5 → Nat) :=
  total B (fun b => total B (fun c =>
    census 1 1 (fun x => J x * (oddHit x b * oddHit x c)) *
      sumI (fun i => if axis b i = axis c i then 0 else 1)))

private theorem exchange (B : List (Box 5)) (J : Window 5 → Nat) :
    sumI (fun i => census 1 1 (payPair B J i)) = Distances B J := by
  have rearr (x : Window 5) (i : Fin 5) (b c : Box 5) :
      J x * (oddHit x b * oddHit x c * (if axis b i = axis c i then 0 else 1)) =
      (if axis b i = axis c i then 0 else 1) * (J x * (oddHit x b * oddHit x c)) := by
    ac_rfl
  let H (i : Fin 5) (x : Window 5) (b c : Box 5) :=
    (if axis b i = axis c i then 0 else 1) * (J x * (oddHit x b * oddHit x c))
  have step (i x) : payPair B J i x = total B (fun b => total B (H i x b)) := by
    simp only [payPair,←total_scale,rearr,H]
  have join (i) : census 1 1 (payPair B J i) =
      total B (fun b => total B (fun c => census 1 1 (fun x => H i x b c))) := by
    rw [funext (step i),census_total 1 1 B (fun x b => total B (H i x b))]
    exact congrArg (total B) (funext fun b => census_total 1 1 B (fun x => H i x b))
  rw [funext join,sumI_swap B (fun i b => total B (fun c => census 1 1 (fun x => H i x b c)))]
  apply congrArg (total B); funext b
  rw [sumI_swap B (fun i c => census 1 1 (fun x => H i x b c))]
  apply congrArg (total B); funext c
  simp only [H,census_mul,Nat.mul_comm _ (census 1 1 _),sumI_mul]

theorem paid (t : Trial B J) (sep : ∀ x i, Triangle B J x i → count B x = 2 →
    2 ≤ total B (fun b => total B (fun c =>
      (oddHit x b * oddHit x c) * (if axis b i = axis c i then 0 else 1)))) :
    6*subtotal J (emptyAt B) ≤ Distances B J := by
  have each (x) : J x * emptyAt B x ≤ sumI (fun i => beacon B J i x) := by
    by_cases k : J x = 0
    · simp [k]
    obtain ⟨i,h⟩ := t.triangles x (by have := t.binary x; omega)
    exact Nat.le_trans (by simp [beacon,h]) (sumI_ge (fun i => beacon B J i x) i)
  have row (i : Fin 5) (x : Window 5) :
      6*allAt i (beacon B J i) x ≤ allAt i (payPair B J i) x := by
    have u (v) : Triangle B J (put x i v) i ↔ Triangle B J x i := by
      simp only [Triangle,allAt,sum4,sum3,put_twice]
    by_cases e : Triangle B J x i
    · have at_v (v) : count B (put x i v) ≤ payPair B J i (put x i v) ∧
          count B (put x i v) + 2*beacon B J i (put x i v) = 2 := by
        have a := (u v).mpr e
        have k := e.1 v
        rcases t.mass _ k with h | h
        · simp [h,beacon,a,k,emptyAt]
        have p := sep _ _ a h
        rw [h]; exact ⟨by simpa only [payPair,k,Nat.one_mul] using p,
          by simp [beacon,a,h,k,emptyAt]⟩
      have := at_v none; have := at_v (some 0)
      have := at_v (some 1); have := at_v (some 2)
      have q := e.2
      simp only [allAt,sum4,sum3] at q ⊢; omega
    have z (v) : beacon B J i (put x i v) = 0 := by simp [beacon,mt (u v).mp e]
    simp [allAt,sum4,sum3,z]
  have line (i) : 6*census 1 1 (beacon B J i) ≤ census 1 1 (payPair B J i) := by
    have a := census_mono 1 1 (row i)
    rw [census_mul,average,average] at a
    omega
  have u := sumI_mono line
  have p := census_mono 1 1 each
  rw [sumI_mul,exchange] at u
  rw [census_sumI 1 1 (beacon B J)] at p
  unfold subtotal; omega

theorem constrain {m p z : Nat} (lo : 86 ≤ p) (eq : z = p+1)
    (budget : 6*z ≤ 2*p + 8*m*(m-1)) : 8 ≤ m ∧ 2*p + 3 ≤ 4*m*(m-1) := by
  rw [Nat.mul_assoc 8] at budget
  rw [Nat.mul_assoc 4]
  have cap : 2*p + 3 ≤ 4*(m*(m-1)) := by omega
  refine ⟨?_,cap⟩
  by_cases u : 8 ≤ m
  · exact u
  have s := Nat.mul_le_mul (by omega : m ≤ 7) (by omega : m-1 ≤ 6)
  omega

end Ternary.Active.Refine.Foot
