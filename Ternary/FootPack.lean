import Ternary.FootTight
import Ternary.Foot

/-! Count box occurrences, not types. The pairing on marked lines is
inherited from oddHit for the same box, even after pruning the island. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {M : Fin d → Window d → Nat}

def hits (K : Window d → Nat) (b : Box d) (x : Window d) := K x * oddHit x b
def area (K : Window d → Nat) (b : Box d) := census 1 1 (hits K b)
def links (M : Fin d → Window d → Nat) (b : Box d) (i : Fin d) (x : Window d) :=
  allAt i (M i) x * oddHit x b
def weight (M : Fin d → Window d → Nat) (b : Box d) := ends (links M b)
def used (K : Window d → Nat) (b : Box d) := if area K b = 0 then 0 else 1

theorem real_edges (r : Runs L K M) (h : Double L) (b : Box d) :
    EvenEdges (hits K b) (links M b) := by
  intro i x
  constructor
  · apply Nat.mul_le_mul_right
    by_cases e : allAt i (M i) x = 0
    · omega
    rw [(r.line i x e).2]; exact r.unit h i x
  have eq : allAt i (links M b i) x =
      allAt i (M i) x * allAt i (fun y => oddHit y b) x := by
    simp only [allAt,sum4,sum3,links,put_twice,Nat.mul_add]
  rw [eq,Nat.mul_mod,Corner.odd_parity,Nat.mul_zero]

theorem weight_eq (M : Fin d → Window d → Nat) (b : Box d) :
    weight M b = census 1 1 (fun x => degree M x * oddHit x b) := by
  unfold weight ends links degree
  apply congrArg (census 1 1)
  funext x
  simp only [Nat.mul_comm _ (oddHit x b),sumI_mul]

theorem sum_area (K : Window d → Nat) (L : List (Box d)) :
    total L (area K) = subtotal K (count L) := by
  unfold area hits subtotal count
  simp only [←total_scale L (oddHit _) (K _)]
  exact (census_total 1 1 L (fun x b => K x * oddHit x b)).symm

theorem sum_weight (M : Fin d → Window d → Nat) (L : List (Box d)) :
    total L (weight M) = census 1 1 (fun x => degree M x * count L x) := by
  rw [show weight M = fun b => census 1 1 (fun x => degree M x * oddHit x b)
    from funext (weight_eq M)]
  unfold count
  simp only [←total_scale L (oddHit _) (degree M _)]
  exact (census_total 1 1 L (fun x b => degree M x * oddHit x b)).symm

private theorem hit_le (b : Box d) (hb : b ∈ L) (x : Window d) : oddHit x b ≤ count L x := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    rw [count,total_cons]
    rcases List.mem_cons.mp hb with e | m
    · subst a; omega
    exact Nat.le_trans (ih m) (Nat.le_add_left _ _)

theorem two_ends (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) (b : Box d) (hb : b ∈ L) (nz : area K b ≠ 0) :
    2 * area K b + 2 ≤ weight M b := by
  have inside (v) (n : hits K b v ≠ 0) : hits K b v = K v ∧ 2 ≤ count L v := by
    have p : oddHit v b ≠ 0 := fun e => n (by simp [hits,e])
    have e : oddHit v b = 1 := by unfold oddHit at *; omega
    have := hit_le b hb v
    have c : count L v % 4 + 2*carry L v = 2 := carry_formula h v
    exact ⟨by simp [hits,e],by omega⟩
  have two (i v) (m : M i v ≠ 0) : allAt i (hits K b) v = 0 ∨ 2 ≤ allAt i (hits K b) v := by
    have a := Corner.odd_parity v b i
    simp only [allAt,sum4,sum3,hits,(r.stays i v m).2,Nat.one_mul] at a ⊢
    omega
  have t := bulk h r loss mini (hits K b) (Nat.pos_of_ne_zero nz)
    (fun v n => ⟨(inside v n).1,by have := (inside v n).2; omega⟩) two
  have c : 2*area K b ≤ subtotal (hits K b) (count L) := by
    rw [area,←census_mul]
    apply census_mono; intro x
    by_cases e : hits K b x = 0
    · simp [e]
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (inside x e).2
  have same : subtotal (hits K b) (degree M) = weight M b := by
    rw [weight_eq]
    apply congrArg (census 1 1); funext x
    by_cases k : K x = 0
    · simp [r.off x k]
    have : K x = 1 := by have := r.binary x; omega
    simp [hits,this,Nat.mul_comm]
  rw [same] at t
  unfold area at *; omega

theorem cap_bound (h : Double L) (r : Runs L K M) (b : Box d) (le : area K b ≤ 32) :
    weight M b ≤ cap (area K b) := by
  apply edge_bound b _ _ _ (real_edges r h b) le
  intro x
  exact Nat.le_trans (Nat.mul_le_mul_right _ (r.binary x)) (Nat.le_of_eq (Nat.one_mul _))

theorem heavy (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) :
    6*subtotal K (emptyAt L) + 4*subtotal K (count L) ≤
      total L (weight M) + 8*subtotal K (occupied L) := by
  have loc (x : Window d) :
      2*degree M x + 4*(K x*count L x) ≤
      degree M x * count L x + 8*(K x * occupied L x) + 2*(K x * emptyAt L x) := by
    by_cases k : K x = 0
    · simp [k,r.off x k]
    have k1 : K x = 1 := by have := r.binary x; omega
    by_cases z : count L x = 0
    · simp [r.hole h x z,z,emptyAt,occupied]
    have e := (core_law h r loss mini).2 x k1
    have c : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    simp only [k1,Nat.one_mul,emptyAt,occupied,z,ite_false]
    by_cases u : count L x = 2
    · rw [u]; omega
    have le := Nat.mul_le_mul_left (degree M x) (show 2 ≤ count L x by omega)
    have s := Nat.mul_le_mul_right (count L x-2) (show 4 ≤ degree M x by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at s
    omega
  have t := census_mono 1 1 loc
  simp only [census_add,census_mul,r.balance] at t
  rw [sum_weight]; unfold subtotal at *
  omega

/-- In any dimension a real box must have a dense footprint. -/
theorem dense (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) :
    ∃ b ∈ L, 11 ≤ area K b ∧ 3*area K b < weight M b := by
  have t := heavy h r loss mini
  have sum : 3*total L (area K) < total L (weight M) := by
    rw [sum_area]
    have := local_mass h K
    unfold Deficient at loss
    omega
  obtain ⟨b,m,p⟩ : ∃ b ∈ L, 3*area K b < weight M b := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt sum
    rw [←total_scale]
    exact total_le _ _ _ (fun b m => Nat.le_of_not_lt (fun e => no ⟨b,m,e⟩))
  refine ⟨b,m,?_,p⟩
  by_cases u : area K b ≤ 10
  · have := Nat.le_trans (cap_bound h r b (by omega)) (short u)
    omega
  omega

theorem six_area (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) (b : Box d) (hb : b ∈ L) :
    area K b = 0 ∨ 6 ≤ area K b := by
  by_cases u : area K b = 0
  · exact .inl u
  by_cases e : area K b ≤ 5
  · have l := two_ends h r loss mini b hb u
    have t := cap_bound h r b (by omega)
    have q : ∀ i : Fin 6, cap i.val < 2*i.val+2 := by decide +kernel
    have w : cap (area K b) < 2*area K b+2 := q ⟨area K b,by omega⟩
    omega
  omega

theorem packing (h : Double L) (r : Runs L K M) (loss : Deficient L K)
    (mini : Irreducible L K) (small : ∀ b, area K b ≤ 32) :
    256*total L (used K) + 57*subtotal K (count L) + 78 ≤
      182*subtotal K (occupied L) := by
  have t := total_le L (fun b => 13*weight M b + 256*used K b) (fun b => 73*area K b) (by
    intro b hb
    have le := small b
    have bound := cap_bound h r b le
    unfold used
    rcases six_area h r loss mini b hb with z|g
    · rw [z] at bound ⊢
      have : cap 0 = 0 := by decide
      simp only [ite_true]; omega
    have := chord g le
    split <;> omega)
  rw [total_plus,total_scale,total_scale,total_scale,sum_area] at t
  have := heavy h r loss mini
  have := (core_law h r loss mini).1
  have := local_mass h K
  omega

end Ternary.Active.Refine.Foot
