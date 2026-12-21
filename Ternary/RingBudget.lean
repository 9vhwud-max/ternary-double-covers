import Ternary.JunctionGlobal

/-! A capacity bound for heavy ordinary corners, with no restriction
on whether the corners and their sources belong to the same island. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}

/-- Weight 4 for an undiscounted full hub and 3 for the 245 case. -/
noncomputable def wt (L : List (Box d)) (x : Window d) :=
  if 21 < Junction.bill L x then 4 else if 18 < Junction.bill L x then 3 else 0

noncomputable def dark (L : List (Box d)) (x : Window d) :=
  if 4 ≤ count L x then 1 else 0

noncomputable def arm (L : List (Box d)) (x : Window d) :=
  if count L x = 2 ∧ crowd L x < 5 then 1 else 0

noncomputable def source (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Gold L i x then wt L x else 0

noncomputable def traffic (L : List (Box d)) (x : Window d) :=
  arm L x * sumI (fun i => allAt i (source L i) x)

theorem wt_pos (L : List (Box d)) (x : Window d) :
    wt L x ≠ 0 ↔ 18 < Junction.bill L x := by
  unfold wt;split <;> (try split) <;> omega

theorem at_four (h : Double L) (w : Five L) (e : 21 < Junction.bill L x)
    (p : Centre L x b c) (a : Gold L i x) : crowd L (flip b x i) = 3 := by
  have n := (Junction.large_full (by omega : 18 < Junction.bill L x)).1
  have r : Junction.rigid L x = 5 := by
    have t : Junction.rigid L x + Junction.ties L x ≤ rich L x := by
      unfold Junction.rigid Junction.ties rich; rw [←sumI_add]
      apply sumI_mono; intro k
      split <;> split <;> split <;> try omega
      all_goals grind [Junction.Bridge]
    have := (Junction.branches (by omega : Junction.bill L x ≠ 0)).2
    have := limited L x
    omega
  rw [rigidity h w p n] at r
  have le : ∀ k, (if Gold L k x ∧ crowd L (flip b x k) = 3 then 1 else 0 : Nat) ≤
      HubBox.g L x k := by intro k;unfold HubBox.g;split <;> split <;> grind
  have t := full_sum le (r.trans n.symm) i
  simp only [HubBox.g,a,true_and,ite_true] at t
  split at t <;> omega

private theorem line (h : Double L) (w : Five L) (m : count L x = 2)
    (i : Fin d) :
    allAt i (source L i) x ≤ (if crowd L x = 4 then 3 else 4) * vote L x i := by
  by_cases yes : ∃ u, source L i (put x i u) ≠ 0
  case neg =>
    have z (u) : source L i (put x i u) = 0 :=
      Classical.byContradiction (fun a => yes ⟨u,a⟩)
    simp [allAt,sum4,sum3,z]
  obtain ⟨u,v⟩ := yes
  let y := put x i u
  have a : Gold L i y := by
    unfold source at v;split at v
    · assumption
    contradiction
  have e : 18 < Junction.bill L y := by
    apply (wt_pos L y).mp
    simpa only [source,show Gold L i (put x i u) from a,ite_true] using v
  have n := (Junction.large_full e).1
  have ty := five w n
  obtain ⟨b,c,p⟩ := HubBox.centre h (Junction.branches (by omega : Junction.bill L y ≠ 0)).1
  have s := step_gold a
  obtain ⟨pb,pc,ne⟩ := p.sides h s
  have ord (f : Window d → Nat) : allAt i f x =
      f (put y i none) + f y + f (flip b y i) + f (flip c y i) := by
    have l := order _ _ _ pb pc ne (at_side p.2.1 i) (at_side p.2.2.1 i)
      (fun z => f (put y i z))
    rw [put_back] at l
    rw [show allAt i f x = allAt i f y by simp only [y,allAt,put_twice]]
    exact l
  have z (r : Window d) (q : count L r = 0 ∨ crowd L r < 5) : source L i r = 0 := by
    suffices wt L r = 0 by simp [source,this]
    apply Classical.byContradiction;intro l
    have a := (wt_pos L r).mp l
    have := five w (Junction.large_full a).1
    have := (Junction.branches (by omega : Junction.bill L r ≠ 0)).1.1
    omega
  have tv : vote L x i = 1 := by
    have ax := (gold_fixed L i x u).mp a
    simp [vote,(step_gold ax).1]
  rw [ord,tv,Nat.mul_one,z _ (.inl s.2),
    z _ (.inr (Nat.lt_succ_of_le (HubBox.profile h p a ty).2.2)),
    z _ (.inr (Nat.lt_succ_of_le (HubBox.profile h p.swap a ty).2.2))]
  simp only [source,a,ite_true,Nat.zero_add,Nat.add_zero]
  by_cases high : 21 < Junction.bill L y
  · have no : crowd L x ≠ 4 := by
      intro tt
      let f (r : Window d) := if count L r = 2 ∧ crowd L r = 4 then 1 else 0
      have pos : 1 ≤ allAt i f x := by
        have ex : f x = 1 := by simp [f,m,tt]
        have sub : f (put x i (axis x i)) ≤ allAt i f x := by
          generalize axis x i = v
          cases v with
          | none => simp only [allAt,sum4];omega
          | some k =>
            rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
              simp only [allAt,sum4,sum3] <;> omega
        rw [put_back,ex] at sub;exact sub
      rw [ord] at pos
      simp [f,s.2,ty,at_four h w high p a,at_four h w high p.swap a] at pos
    simp [wt,high,no]
  simp only [wt,high,ite_false,e,ite_true]
  split <;> omega

theorem arm_cap (h : Double L) (w : Five L) (x : Window d) :
    traffic L x ≤ 12 := by
  unfold traffic arm
  split
  · rename_i v
    have s := sumI_mono (line h w v.1)
    rw [sumI_mul,show sumI (vote L x) = crowd L x by rfl] at s
    split at s <;> omega
  simp


theorem sum_rows (i : Fin d) (f g : Window d → Nat) :
    census 1 1 (fun x => f x * allAt i g x) =
      census 1 1 (fun x => g x * allAt i f x) := by
  have e (f g : Window d → Nat) : allAt i (fun x => f x * allAt i g x) =
      fun x => allAt i f x * allAt i g x := by
    funext x; simp only [allAt,sum4,sum3,put_twice,Nat.add_mul]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
  rw [←average i,←average i,e,e]
  apply congrArg (census 1 1)
  funext x;exact Nat.mul_comm _ _

def light (i : Fin d) (x : Window d) := if axis x i = none then 0 else 1

def row (i : Fin d) (f : Window d → Nat) (x : Window d) :=
  light i x * allAt i (fun y => light i y * f y) x

theorem row_symm (i : Fin d) (f g : Window d → Nat) :
    census 1 1 (fun x => f x * row i g x) =
      census 1 1 (fun x => g x * row i f x) := by
  simp only [row,←Nat.mul_assoc,Nat.mul_comm _ (light _ _)]
  exact sum_rows _ _ _

def scan (M : Fin d → Nat) (f : Window d → Nat) (x : Window d) :=
  sumI fun i => M i * row i f x

theorem scan_symm (M : Fin d → Nat) (f g : Window d → Nat) :
    census 1 1 (fun x => f x * scan M g x) =
      census 1 1 (fun x => g x * scan M f x) := by
  simp only [scan,←sumI_mul,census_sumI]
  apply congrArg sumI;funext i
  simp only [Nat.mul_left_comm _ (M i),census_mul,row_symm i f g]

noncomputable def paths (L : List (Box d)) (M : Fin d → Nat) (f : Window d → Nat) (x : Window d) :=
  sumI fun i => if Gold L i x then
    allAt i (fun p => arm L p * scan M f p) x else 0

noncomputable def routes (L : List (Box d)) (M : Fin d → Nat) := paths L M (dark L)

theorem reverse_paths (L : List (Box d)) (M : Fin d → Nat) (f : Window d → Nat) :
    census 1 1 (fun x => wt L x * paths L M f x) =
      census 1 1 (fun y => f y * scan M (traffic L) y) := by
  rw [scan_symm]
  let r (x : Window d) := arm L x * scan M f x
  have e (x : Window d) :
      wt L x * paths L M f x = sumI fun i => source L i x * allAt i r x := by
    unfold paths;rw [←sumI_mul]
    apply congrArg sumI;funext i
    by_cases a : Gold L i x <;> simp [source,a,r]
  have q (x : Window d) :
      traffic L x * scan M f x = sumI fun i => r x * allAt i (source L i) x := by
    unfold traffic r
    rw [sumI_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (scan M f x)]
  simp only [e,q,census_sumI]
  apply congrArg sumI;funext i
  exact sum_rows i _ _

theorem row_cap (h : Double L) (w : Five L) (m : 4 ≤ count L x) (i : Fin d) :
    row i (traffic L) x ≤ 24 := by
  have z : traffic L x = 0 := by simp [traffic,arm,show count L x ≠ 2 by omega]
  have a := arm_cap h w (put x i (some 0))
  have b := arm_cap h w (put x i (some 1))
  have c := arm_cap h w (put x i (some 2))
  have d : traffic L (put x i (axis x i)) = 0 := by rw [put_back,z]
  simp only [row,light,allAt,sum4,sum3,axis_put_self,ite_true,Option.some_ne_none,
    ite_false,Nat.zero_mul,Nat.one_mul]
  cases e : axis x i with
  | none => simp
  | some k =>
    rw [e] at d
    simp only [Option.some_ne_none,ite_false,Nat.one_mul]
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> omega

/-- Ordered heavy corners are paid against an actual global census, not
a separate allowance per connected region. -/
theorem capacity (h : Double L) (w : Five L) (M : Fin d → Nat) :
    census 1 1 (fun x => wt L x * routes L M x) ≤
      24 * sumI M * census 1 1 (dark L) := by
  unfold routes; rw [reverse_paths,←census_mul]
  apply census_mono; intro x
  by_cases a : 4 ≤ count L x
  · simp only [dark,a,ite_true,Nat.one_mul,Nat.mul_one]
    unfold scan;rw [←sumI_mul]
    apply sumI_mono;intro i
    rw [Nat.mul_comm 24]; exact Nat.mul_le_mul_left _ (row_cap h w a i)
  simp [dark,a]

end Ternary.Active.Refine.Foot.Offset.Front.Purse
