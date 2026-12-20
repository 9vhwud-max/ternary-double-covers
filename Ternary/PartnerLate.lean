import Ternary.IslandBudget
import Ternary.ActiveStar

/-! Taking the suffix charges into account before choosing an island.
The coefficient q controls how much weight is assigned to ordinary
multiplicity deficit relative to the suffix correction. -/
namespace Ternary.Active.Refine.PartnerLate
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat} {q : Nat}

def Budget (L : List (Box d)) (K : Window d → Nat) (q : Nat) : Prop :=
  q*subtotal K (count L) + 9*subtotal K (fun x => emptyAt L x * late L x) <
    q*census 1 1 K + 11*subtotal K (fun x => occupied L x * late L x)

theorem ordinary (h : Double L) {x : Window d} {i : Fin d} (z : count L x = 0)
    (s : selected L (rank L) i x) (m : many L (rank L) i x = 1)
    (n : axis x i ≠ none) : late L x = 1 := by
  apply ite_eq_left
  refine ⟨i,s,m,?_⟩
  apply Classical.byContradiction
  intro no
  have only (j) (hj : field L j x % 2 = 1) : j=i := by
    have eq := Nat.le_antisymm (s.2 j hj) (Nat.le_of_not_lt fun lt => no ⟨j,hj,lt⟩)
    apply Classical.byContradiction
    intro ne
    have each (k : Fin d) : (if k=i then 1 else 0) + (if k=j then 1 else 0) ≤
        (if rank L k = rank L i then field L k x % 2 else 0) := by
      by_cases a : k=i
      · subst k; simp [s.1,Ne.symm ne]
      by_cases b : k=j
      · subst k; simp [hj,eq,ne]
      simp [a,b]
    have g := sumI_mono each
    rw [sumI_add,sumI_delta,sumI_delta] at g
    change 1+1 ≤ many L (rank L) i x at g
    omega
  have even (j) : term L x j % 2 = (0:Nat)%2 := by
    by_cases e : j=i
    · subst j; simp [term,n]
    have : field L j x % 2 ≠ 1 := fun a => e (only j a)
    unfold term; split <;> omega
  have nul : carry L x = 0 := by
    have := mod_sum (g:=fun _ => 0) even
    rw [sumI_zero] at this
    exact this
  have val : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  rw [z,nul] at val
  contradiction

private theorem split_late (L : List (Box d)) :
    census 1 1 (late L) = census 1 1 (fun x => emptyAt L x * late L x) +
      census 1 1 (fun x => occupied L x * late L x) := by
  rw [←census_add]
  apply congrArg (census 1 1)
  funext x
  by_cases z : count L x = 0 <;> simp [emptyAt,occupied,z]

private theorem occupied_le (L : List (Box d)) (x) : occupied L x * late L x ≤ 1 := by
  unfold occupied late; split <;> split <;> decide

theorem late_cap (L : List (Box d)) (K : Window d → Nat) :
    subtotal K (fun x => occupied L x * late L x) ≤ census 1 1 K := by
  apply census_mono
  intro x
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (K x) (occupied_le L x)

def Margin (L : List (Box d)) (K : Window d → Nat) (q r : Nat) : Prop :=
  q*subtotal K (count L) + 9*subtotal K (fun x => emptyAt L x * late L x) +
    r*census 1 1 K < q*census 1 1 K + 11*subtotal K (fun x => occupied L x * late L x)

theorem margin_island (h : Double L) (w : Five L) (small : L.length < 2^d)
    {r : Nat} (hq : 11 ≤ q) (hr : r*2^d < q) :
    ∃ K a i, Island L K a i ∧ census 1 1 K ≤ 1024 ∧ Margin L K q r := by
  let f := fun x => q*count L x + 9*(emptyAt L x * late L x) + r
  let g := fun x => q + 11*(occupied L x * late L x)
  have suffix := late_occupied h w
  rw [split_late] at suffix
  have gap : q*(2^d * L.length) + r*4^d < q*4^d := by
    have x := Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos d)
    rw [Nat.mul_assoc,←Nat.mul_pow] at x
    have y := Nat.mul_le_mul_left q (Nat.mul_le_mul_left (2^d) (Nat.succ_le_of_lt small))
    rw [Nat.mul_succ,←Nat.mul_pow,Nat.mul_add] at y
    simp only [Nat.reduceMul] at x y
    omega
  have bad : census 1 1 f < census 1 1 g := by
    unfold f g
    simp only [census_add,census_mul,census_count,census_const,Nat.reduceMul,Nat.reduceAdd]
    omega
  obtain ⟨K,b,cl,loss,path⟩ := minimal _ _ bad L
  have goal : Margin L K q r := by
    unfold f g at loss
    simp only [Nat.mul_add,Nat.mul_left_comm (K _) q,Nat.mul_left_comm (K _) 9,
      Nat.mul_left_comm (K _) 11,Nat.mul_comm (K _) r,Nat.mul_comm (K _) q,
      census_add,census_mul] at loss
    exact loss
  obtain ⟨a,ha,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt loss
    apply census_mono
    intro x
    by_cases nz : K x = 0
    · simp [nz]
    apply Nat.mul_le_mul_left
    have p : count L x ≠ 0 := fun z => no ⟨x,nz,z⟩
    have even : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    have up := Nat.mul_le_mul_left q (show 2 ≤ count L x by omega)
    have := occupied_le L x
    unfold f g
    omega
  obtain ⟨i,hi⟩ := live_at h z
  have fix (v) (hv : K v ≠ 0) := (fixed_outside hi (path a v ha hv)).1
  have sz := size_bound _ _ _ b fix
  exact ⟨K,a,i,⟨b,cl,by have := b a; omega,z,hi,fun c => path a c ha,fix,sz⟩,
    Nat.le_trans sz (Nat.pow_le_pow_right (show 0<4 by decide) (w i)),goal⟩

theorem locate (h : Double L) (w : Five L) (small : L.length < 2^d) (hq : 11 ≤ q) :
    ∃ K a i, Island L K a i ∧ census 1 1 K ≤ 1024 ∧ Budget L K q := by
  obtain ⟨K,a,i,s,sz,b⟩ := margin_island h w small (r:=0) hq (by simp; omega)
  exact ⟨K,a,i,s,sz,by simpa [Margin,Budget] using b⟩

theorem Budget.bound (z : Budget L K q) (sz : census 1 1 K ≤ 1024) (big : 11264 ≤ q) :
    subtotal K (count L) ≤ census 1 1 K := by
  apply Nat.le_of_not_lt; intro e
  have a := Nat.mul_le_mul_left q (Nat.succ_le_of_lt e)
  rw [Nat.mul_succ] at a
  have := late_cap L K
  unfold Budget at z
  omega

theorem strict_island (h : Double L) (w : Five L) (small : L.length < 2^d)
    (big : 11*2^d < q) :
    ∃ K a i, Island L K a i ∧ sumI (component L i) = 5 ∧ census 1 1 K ≤ 1024 ∧
      subtotal K (count L) < census 1 1 K ∧ Margin L K q 11 := by
  have pos := Nat.two_pow_pos d
  obtain ⟨K,a,i,S,sz,z⟩ := margin_island h w small (by omega) big
  have loss : subtotal K (count L) < census 1 1 K := by
    apply Nat.lt_of_not_ge; intro e
    have := Nat.mul_le_mul_left q e
    have := late_cap L K
    unfold Margin at z
    omega
  refine ⟨K,a,i,S,Nat.le_antisymm (w i) ?_,sz,loss,z⟩
  apply Nat.le_of_not_lt; intro lo
  have nil (v : Window d) (j : Fin d) (nz : K v ≠ 0) : bridgeFlag L j v = 0 := by
    apply ite_eq_right
    rintro ⟨r,_⟩
    have eq := (fixed_outside S.direction (S.connected _ nz)).2 _ r.1
    have := same_block_size eq
    have := competitors _ r.1
    have := r.2.2.2.1
    omega
  have zero (v) : K v * sumI (fun j => bridgeFlag L j v) = 0 := by
    by_cases eq : K v = 0
    · simp [eq]
    rw [show (fun j => bridgeFlag L j v) = fun _ => 0 from funext (fun j => nil v j eq),
      sumI_zero,Nat.mul_zero]
  have x : bridgeIn L K = 0 := by
    unfold bridgeIn subtotal; rw [funext zero,census_const,Nat.zero_mul]
  have := island_bridge h w S.closed
  omega

end Ternary.Active.Refine.PartnerLate
