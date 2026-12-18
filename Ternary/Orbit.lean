import Ternary.Shop
namespace Ternary.Chart
open Lower
variable {d : Nat}

/-- Weight of a function on the one-point windows of an occurrence. -/
def walk (P Q : Nat) (b : Box d) (f : Window d → Nat) :=
  census P Q (fun c => if vol c b = 1 then f c else 0)

theorem walk_flip (P Q : Nat) (b : Box d) (i : Fin d) (f : Window d → Nat) :
    walk P Q b (fun c => f (flip b c i)) = walk P Q b f := by
  suffices aux : ∀ g : Window d → Nat,
      census P Q (fun c => g (flip b c i)) = census P Q g by
    simpa only [vol_flip, walk] using aux (fun c => if vol c b = 1 then f c else 0)
  clear f
  intro g
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [census, census]
      have perm (s : Side) (p : Cut → Nat) :
          p (switch s none) = p none ∧
          p (switch s (some 0)) + p (switch s (some 1)) + p (switch s (some 2)) =
          p (some 0) + p (some 1) + p (some 2) := by
        cases s with
        | one v => exact ⟨rfl, rfl⟩
        | omitOne v =>
          have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
          rcases this with rfl | rfl | rfl <;> constructor <;> first | rfl | simp [switch]; omega
      apply congrArg (census P Q)
      funext x
      have h := perm b.1 (fun u => g (u,x))
      exact congr (congrArg Nat.add (congrArg (P*·) h.1)) (congrArg (Q*·) h.2)
    | succ j =>
      rw [census, census]
      exact ih b.2 j (fun x => P*g (none,x) + Q*(g (some 0,x)+g (some 1,x)+g (some 2,x)))

variable (P Q : Nat) (b : Box d)

theorem walk_add (f g : Window d → Nat) :
    walk P Q b (fun c => f c + g c) = walk P Q b f + walk P Q b g := by
  unfold walk
  rw [← census_add]
  apply congrArg (census P Q); funext c; split <;> simp

theorem walk_mul (a : Nat) (f : Window d → Nat) :
    walk P Q b (fun c => a*f c) = a*walk P Q b f := by
  unfold walk
  rw [← census_mul]
  apply congrArg (census P Q); funext c; split <;> simp

theorem walk_mono {f g : Window d → Nat} (h : ∀ c, vol c b = 1 → f c ≤ g c) :
    walk P Q b f ≤ walk P Q b g := by
  apply census_mono
  intro c
  split
  · exact h c (by assumption)
  · exact Nat.le_refl _

theorem walk_axes (f : Fin d → Window d → Nat) :
    walk P Q b (fun c => sumI (fun i => f i c)) = sumI (fun i => walk P Q b (f i)) := by
  unfold walk
  rw [← census_sumI]
  apply congrArg (census P Q); funext c
  by_cases h : vol c b = 1 <;> simp only [h, ite_true, ite_false, sumI_zero]

theorem walk_total (L : List (Box d)) (f : Box d → Window d → Nat) :
    total L (fun a => walk P Q a (f a)) =
      census P Q (fun c => total (units L c) (fun a => f a c)) := by
  unfold walk
  rw [← census_total]
  apply congrArg (census P Q); funext c
  induction L with
  | nil => rfl
  | cons a l ih =>
    unfold units at *
    rw [total_cons, ih,List.filter_cons]
    by_cases h : vol c a = 1 <;> simp [h]

theorem good_bit (L : List (Box d)) (c : Window d) (i : Fin d) : good L c i < 2 := by
  unfold good; repeat' split <;> try omega

theorem good_flip (L : List (Box d)) (c : Window d) (i : Fin d) :
    good L (flip b c i) i = good L c i := by
  unfold good flip
  rw [axis_put_self, put_twice]
  cases axis b i <;> cases axis c i <;> rfl

theorem good_pair {L : List (Box d)} (c : Window d)
    (i : Fin d) (hb : b ∈ units L c) : good L c i ≤ pairDir b i := by
  cases he : axis c i with
  | none => simp [good, he]
  | some v =>
    obtain ⟨hp,hr⟩ := restored c i v he
    let p := put c i none
    change child p i v = c at hr
    rw [← hr] at hb ⊢
    rw [child_good L p i hp v]
    split
    · next h0 =>
      have hz := List.length_eq_zero_iff.mp h0
      rw [child_edges L p hz i hp] at hb
      have hh := edge_pair L p i b (List.mem_filter.mp hb).1
      rw [pairDir, hh]; split <;> omega
    · exact Nat.zero_le _

end Ternary.Chart
