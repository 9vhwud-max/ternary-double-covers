import Ternary.IslandBudget
import Ternary.IslandSizeTable

/-!
# Small sets cannot span too many productive lines

Split by any axis. A counted line in the splitting direction needs
three points of the set; at least two avoid the first slice and at
least one avoids both the first and second slices. Distinct such lines
are disjoint. All other counted lines are internal to individual slices.
-/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}

namespace SmallGrid

private theorem maxCase (a b : Nat) : max a b = a ∨ max a b = b := by omega

private theorem largest (f : Cut → Nat) : ∃ a, ∀ b, f b ≤ f a := by
  let M := max (max (f none) (f (some 0))) (max (f (some 1)) (f (some 2)))
  have found : ∃ a, f a=M := by
    unfold M
    rcases maxCase (max (f none) (f (some 0)))
      (max (f (some 1)) (f (some 2))) with l|r
    · rcases maxCase (f none) (f (some 0)) with x|x
      · exact ⟨none,(l.trans x).symm⟩
      · exact ⟨some 0,(l.trans x).symm⟩
    · rcases maxCase (f (some 1)) (f (some 2)) with x|x
      · exact ⟨some 1,(r.trans x).symm⟩
      · exact ⟨some 2,(r.trans x).symm⟩
  obtain ⟨a,h⟩ := found
  refine ⟨a,?_⟩
  intro b
  rw [h]
  unfold M
  cases b with
  | none => omega
  | some t =>
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with e|e|e <;> subst t <;> omega

theorem descending (f : Cut → Nat) :
    ∃ a b c v, f b ≤ f a ∧ f c ≤ f b ∧ f v ≤ f c ∧
      ∀ g : Cut → Nat, g a+g b+g c+g v=sum4 g := by
  obtain ⟨a,ha⟩ := largest f
  obtain ⟨v,c,b,m,n,r⟩ := arrange f a
  exact ⟨a,b,c,v,ha b,n,m,fun g => by have := r g; omega⟩

/-- At most one mark per line. A marked line needs three points of P. -/
def Marks (P : Window d → Nat) (M : Fin d → Window d → Nat) :=
  ∀ i c, allAt i (M i) c = 0 ∨ (allAt i (M i) c = 1 ∧ 3 ≤ allAt i P c)

private theorem slices (P : Window (d+1) → Nat) :
    census 1 1 P = sum4 (fun u => census 1 1 (fun x => P (u,x))) := by
  simp only [census,sum4,sum3,Nat.one_mul,census_add]

private theorem split (P : Window (d+1) → Nat) (M : Fin (d+1) → Window (d+1) → Nat)
    (bound : ∀ x, P x ≤ 1) (h : Marks P M) (lo : census 1 1 P ≤ 43) :
    sum4 (fun u => capacity (census 1 1 (fun x => P (u,x)))) +
      census 1 1 (M 0) ≤ capacity (census 1 1 P) := by
  let n (u) := census 1 1 (fun x => P (u,x))
  let pay (x : Window d) := sum4 (fun u => M 0 (u,x))
  obtain ⟨a,b,c,v,ab,bc,cv,perm⟩ := descending n
  have bill : census 1 1 (M 0) = census 1 1 pay := by
    simp only [pay,census,sum4,sum3,Nat.one_mul]
  have row (x : Window d) : 3*pay x ≤ P (a,x)+P (b,x)+P (c,x)+P (v,x) ∧
      2*pay x ≤ P (b,x)+P (c,x)+P (v,x) ∧ pay x ≤ P (c,x)+P (v,x) := by
    have p := h 0 (a,x)
    change pay x = 0 ∨ pay x = 1 ∧ 3 ≤ sum4 (fun u => P (u,x)) at p
    rw [←perm] at p
    have := bound (a,x)
    have := bound (b,x)
    omega
  have all := census_mono 1 1 fun x => (row x).1
  have three := census_mono 1 1 fun x => (row x).2.1
  have two := census_mono 1 1 fun x => (row x).2.2
  simp only [census_mul,census_add] at all three two
  have total : census 1 1 P = n a+n b+n c+n v := (slices P).trans (perm n).symm
  rw [←perm (fun u => capacity (n u)),bill,total]
  rw [total] at lo
  exact combine ab bc cv lo all three two

theorem local_capacity (P : Window d → Nat) (M : Fin d → Window d → Nat)
    (bound : ∀ x, P x ≤ 1) (h : Marks P M) (lo : census 1 1 P ≤ 43) :
    census 1 1 (fun c => sumI (fun i => M i c)) ≤ capacity (census 1 1 P) := by
  induction d with
  | zero =>
    change 0 ≤ _
    exact Nat.zero_le _
  | succ d ih =>
    have stage (u : Cut) :
        census 1 1 (fun x : Window d => sumI (fun i => M i.succ (u,x))) ≤
        capacity (census 1 1 (fun x => P (u,x))) := by
      apply ih (fun x => P (u,x)) (fun i x => M i.succ (u,x))
        (fun x => bound (u,x)) (fun i x => h i.succ (u,x))
      rw [slices] at lo
      obtain ⟨a,b,c,eq⟩ : ∃ a b c, ∀ g : Cut → Nat,
          g u+(g a+g b+g c)=sum4 g := by
        obtain ⟨a,b,c,_,_,eq⟩ := arrange (fun _ => 0) u
        exact ⟨a,b,c,eq⟩
      rw [←eq] at lo
      omega
    have a := stage none
    have b := stage (some 0)
    have c := stage (some 1)
    have e := stage (some 2)
    have s := split P M bound h lo
    change census 1 1 (fun x => M 0 x + sumI (fun i => M i.succ x)) ≤ _
    rw [census_add,slices (fun x => sumI (fun i => M i.succ x))]
    simp only [sum4,sum3] at s ⊢
    omega

end SmallGrid


/-- Count one incidence for each productive direction at each hole
of the island, rather than counting that line at all four positions. -/
noncomputable def productiveMarks (L : List (Box d)) (K : Window d → Nat)
    (i : Fin d) (x : Window d) :=
  K x * (emptyAt L x * vote L x i)

noncomputable def productiveCount (L : List (Box d)) (K : Window d → Nat) :=
  census 1 1 (fun x => sumI (fun i => productiveMarks L K i x))

theorem marked_holes (h : Double L) (K : Window d → Nat) :
    subtotal K (emptyAt L) ≤ productiveCount L K := by
  apply census_mono
  intro c
  by_cases z : count L c=0
  · obtain ⟨i,hi⟩ := live_at h z
    apply Nat.le_trans _ (sumI_ge (fun j => productiveMarks L K j c) i)
    simp [productiveMarks,vote,hi]
  simp [emptyAt,z]

theorem marks_supported (h : Double L) (bound : ∀ x, K x ≤ 1) (cl : ClosedOn L K) :
    SmallGrid.Marks (fun c => K c * occupied L c) (productiveMarks L K) := by
  intro i c
  by_cases e : ∃ u, productiveMarks L K i (put c i u) ≠ 0
  · obtain ⟨u,hu⟩ := e
    have hs : serves L i (put c i u) := by
      apply Classical.byContradiction
      intro no; simp [productiveMarks,vote,no] at hu
    have hi : serves L i c := by
      simpa only [put_twice,put_back] using keep hs (axis c i)
    have kc : K c = 1 := by
      have nz : K (put c i u) ≠ 0 := by
        intro z; simp [productiveMarks,z] at hu
      rw [cl c i hi u] at nz
      have := bound c
      omega
    have pos : 0 < allAt i (productiveMarks L K i) c := by
      obtain ⟨a,b,g,_,_,perm⟩ := arrange (fun _ => 0) u
      rw [allAt,←perm]; omega
    have unique := odd_unique h i c hi.1.1
    have one (t) : vote L (put c i t) i = 1 := ite_eq_left (keep hi t)
    have pair (t) : emptyAt L (put c i t) + occupied L (put c i t) = 1 := by
      unfold emptyAt occupied; split <;> omega
    have := pair none
    have := pair (some 0)
    have := pair (some 1)
    have := pair (some 2)
    simp only [allAt,sum4,sum3,productiveMarks,cl c i hi,kc,one,Nat.mul_one,Nat.one_mul]
      at pos unique ⊢
    omega
  have zero (t) : productiveMarks L K i (put c i t) = 0 :=
    Classical.byContradiction (fun nz => e ⟨t,nz⟩)
  left; simp [allAt,sum4,sum3,zero]

theorem island_capacity (h : Double L) (bound : ∀ x, K x ≤ 1) (cl : ClosedOn L K)
    (small : subtotal K (occupied L) ≤ 43) :
    productiveCount L K ≤ SmallGrid.capacity (subtotal K (occupied L)) := by
  apply SmallGrid.local_capacity _ _ _ (marks_supported h bound cl) small
  intro x
  have := bound x
  unfold occupied; split <;> omega

theorem local_mass (h : Double L) (K : Window d → Nat) :
    subtotal K (emptyAt L) + subtotal K (occupied L) = census 1 1 K ∧
      2*subtotal K (occupied L) ≤ subtotal K (count L) := by
  unfold subtotal
  constructor
  · rw [←census_add]
    apply congrArg (census 1 1)
    funext x
    unfold emptyAt occupied
    split <;> omega
  rw [←census_mul]
  apply census_mono
  intro x
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  have e : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  unfold occupied; split <;> omega

/-- This uses no restriction on strongly connected components, just
closure under productive lines. -/
theorem island_minimum (h : Double L) (bound : ∀ x, K x ≤ 1) (cl : ClosedOn L K)
    (deficit : subtotal K (count L) < census 1 1 K) :
    44 ≤ subtotal K (occupied L) ∧ 45 ≤ subtotal K (emptyAt L) ∧ 89 ≤ census 1 1 K := by
  obtain ⟨eq,le⟩ := local_mass h K
  have a := marked_holes h K
  by_cases small : subtotal K (occupied L) ≤ 43
  · have := Nat.le_trans (island_capacity h bound cl small) (SmallGrid.linear small)
    omega
  omega

theorem large_island (h : Double L) (small : L.length < 2^d) :
    ∃ K a i, Island L K a i ∧ subtotal K (count L) < census 1 1 K ∧
      44 ≤ subtotal K (occupied L) ∧ 45 ≤ subtotal K (emptyAt L) ∧
      89 ≤ census 1 1 K := by
  obtain ⟨K,a,i,S,e⟩ := isolate h small
  exact ⟨K,a,i,S,e,island_minimum h S.binary S.closed e⟩

end Ternary.Active.Refine
