import Ternary.DualLine

/-! One fee per physical occurrence. Billing a box by the number of
directions that can be completed *simultaneously*, not just by its size. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {K : Window d → Nat}

open Carrier

def Rich (L : List (Box d)) (b : Box d) (n : Nat) :=
  ∃ y u v k, atPoint L y = [u,v] ∧ (b=u ∨ b=v) ∧ n ≤ sumI (support L y u v k)

noncomputable def feeBox (L : List (Box d)) (b : Box d) :=
  if Rich L b 3 then 0 else if Rich L b 2 then 4 else 11

noncomputable def book (L : List (Box d)) (x : Window d) :=
  total L (fun b => oddHit x b * feeBox L b)

theorem value (L : List (Box d)) :
    census 1 1 (book L) = 2^d * total L (feeBox L) := by
  unfold book
  rw [census_total 1 1 L (fun x b => oddHit x b * feeBox L b)]
  simp only [Nat.mul_comm (oddHit _ _) (feeBox _ _),census_mul,odd_count,
    Nat.mul_comm (feeBox _ _) (2^d),total_scale]

theorem ceiling (L : List (Box d)) (x : Window d) :
    book L x ≤ 11*count L x := by
  unfold count book; rw [← total_scale]
  apply total_le; intro b _
  rw [Nat.mul_comm (oddHit _ _)]
  apply Nat.mul_le_mul_right; unfold feeBox; repeat' first | omega | split

theorem tariff (cov : Double L) (z : count L x = 2) :
    (2 ≤ stars L x → book L x ≤ 8) ∧ (3 ≤ stars L x → book L x = 0) := by
  have q (n : Nat) (lo : 2 ≤ n) (a : n ≤ stars L x) (b) (p : oddHit x b = 1)
      (m : b ∈ L) : Rich L b n := by
    obtain ⟨u,v,e⟩ := two z
    obtain ⟨i,t⟩ : ∃ i, serves L i x := by
      apply Classical.byContradiction; intro no
      have f (j) : vote L x j = 0 := ite_eq_right (fun v => no ⟨j,v⟩)
      have g := star_cap L x; rw [crowd,funext f,sumI_zero] at g; omega
    have h := Foot.Offset.Carrier.marked.mpr ⟨m,p⟩
    simp only [e,List.mem_cons] at h
    exact ⟨x,u,v,i,e,by grind,Nat.le_trans a (split_bound cov e t).2⟩
  constructor
  · intro a
    rw [show 8 = 4 * count L x by omega]
    unfold book count; rw [←total_scale]
    apply total_le; intro b m
    by_cases p : oddHit x b = 1
    · have e := q 2 (by decide) a b p m
      simp [feeBox,e,p]; split <;> omega
    have : oddHit x b = 0 := by unfold oddHit at *; omega
    simp [this]
  intro a
  have h : book L x ≤ total L (fun _ => 0) := by
    apply total_le; intro b m
    by_cases p : oddHit x b = 1
    · simp [feeBox,q 3 (by decide) a b p m]
    have : oddHit x b = 0 := by unfold oddHit at *; omega
    simp [this]
  rw [total_const] at h; omega

theorem sparse_support {b : Box d} {n : Nat} (h : Rich L b n) : n ≤ pairs b := by
  obtain ⟨y,u,v,k,e,t,a⟩ := h
  refine Nat.le_trans a ?_
  rw [←sumI_pairs]
  apply sumI_mono; intro j
  unfold Carrier.support splitAxes component
  split
  · rename_i m
    have r : isPair (axis b j) = 1 := by rcases t with eq|eq; rw [eq,m.1]; rw [eq,m.2.1]
    rw [r]; repeat' first | omega | split
  exact Nat.zero_le _

end Ternary.Active.Refine.Foot.Offset.Dual
