import Ternary.RingTightFinal
namespace Ternary.Active.Refine.Foot.Offset.SpanT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

def B (n : Nat) := max (max (2*n-2) (3*n-4)) (max (4*n-8) (5*n-16))

private theorem join (r s : Nat) (lim : r+s ≤ 12) :
    B r + B s + 2*min r s ≤ B (r+s) := by
  unfold B;omega

noncomputable def pr (f : Window d → Nat) (k : Fin d) (x : Window d) :=
  if allAt k f x = 0 then 0 else 1

theorem shadows (f : Window d → Nat) (b : ∀ x, f x ≤ 1) (lim : census 1 1 f ≤ 12) :
    4*(d*census 1 1 f) ≤ sumI (fun k => census 1 1 (pr f k)) + 2*B (census 1 1 f) := by
  induction d with
  | zero => simp
  | succ n ih =>
    let g (u : Cut) (x : Window n) := f (u,x)
    let h (u) := census 1 1 (g u)
    have size : census 1 1 f = h none + (h (some 0)+h (some 1)+h (some 2)) := by
      simp only [census,Nat.one_mul,census_add];rfl
    rw [size] at lim ⊢
    let q (x : Window n) := if g none x + (g (some 0) x + g (some 1) x + g (some 2) x)=0 then 0 else 1
    have head : census 1 1 (pr f 0) = 4*census 1 1 q := by
      rw [census];simp only [Nat.one_mul]
      change census 1 1 (fun x => q x + (q x+q x+q x))=_
      rw [census_add,census_add,census_add];omega
    have dom (u) : h u ≤ census 1 1 q := by
      apply census_mono
      intro x
      have m : g u x ≤ 1 := b _
      unfold q
      split
      · cases u with
        | none => omega
        | some u =>
          rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> omega
      exact m
    let p (u) k := census 1 1 (pr (g u) k)
    have tail (k : Fin n) : census 1 1 (pr f k.succ)=
        p none k + (p (some 0) k + p (some 1) k + p (some 2) k) := by
      rw [census];simp only [Nat.one_mul,census_add];rfl
    have recu (u) (l : h u ≤12) : 4*(n*h u) ≤ sumI (p u) + 2*B (h u) :=
      ih (g u) (fun _ => b _) l
    have := recu none (by omega);have := recu (some 0) (by omega)
    have := recu (some 1) (by omega);have := recu (some 2) (by omega)
    have := dom none;have := dom (some 0);have := dom (some 1);have := dom (some 2)
    have := join (h none) (h (some 0)+h (some 1)+h (some 2)) lim
    have := join (h (some 0)+h (some 1)) (h (some 2)) (by omega)
    have := join (h (some 0)) (h (some 1)) (by omega)
    rw [sumI,head,funext tail,sumI_add,sumI_add,sumI_add,Nat.succ_mul n]
    simp only [Nat.mul_add n]
    omega
end Ternary.Active.Refine.Foot.Offset.SpanT
