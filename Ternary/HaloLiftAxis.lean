import Ternary.HaloAxisVolume
import Ternary.FlareCutEven

/-! A blocked window sees an odd marked edge inside every fixed
cut of the singleton projection. Edges arising from containment
are immaterial, even when projected occurrences repeat. -/
namespace Ternary.HaloLiftAxis
open Lower Chart DawnMix HaloAxis SupportCode Beacon CometInd
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2400000
variable {d : Nat}

private theorem splitTotal {L X Y : List (Box d)} (p : L.Perm (X++Y))
    (f : Box d → Nat) : total L f = total X f + total Y f := by
  have a {U V : List (Box d)} (e : U.Perm V) : total U f = total V f := by
    induction e with
    | nil => rfl
    | cons _ _ h => rw [total_cons,total_cons,h]
    | swap => simp only [total_cons];omega
    | trans _ _ h k => exact h.trans k
  rw [a p];simp [total]

theorem coldCut {L X Y : List (Box d)} (bal : FlareCut.Balanced L)
    (perm : L.Perm (X++Y)) (x : Window d) (c : Active.count L x = 0) :
    CometCore.bit L x ≤ duos X (lit x) + duos Y (lit x) := by
  have e (t : Point d) : tally X t % 2 = tally Y t % 2 := by
    have a : tally L t = tally X t + tally Y t := splitTotal perm (fun b => hit b t)
    have := bal t;omega
  have r : Active.count L x = Active.count X x + Active.count Y x :=
    splitTotal perm (oddHit x)
  have v : Active.count Y x % 2 = total Y (vol x) % 2 := totalMod Y (vol x)
  have := FlareCut.signedRule e x
  have := splitTotal perm (vol x)
  unfold CometCore.bit;omega

def singles (A : List (Box (d+1))) (i : Fin (d+1)) : List (Box d) :=
  A.flatMap fun b => List.replicate (flag i b) (shrink b i)

theorem projected (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :
    Active.count (singles A i) x = R A i x ∧
    total (singles A i) (vol x) = S A i x := by
  have a (f : Box d → Nat) : total (singles A i) f =
      total A (fun b => flag i b * f (shrink b i)) := by
    induction A with
    | nil => rfl
    | cons b A ih =>
      rw [show singles (b::A) i = List.replicate (flag i b) (shrink b i) ++ singles A i
        by simp [singles],total_cons,←ih]
      simp [total]
  exact ⟨a (oddHit x),a (vol x)⟩

variable {A M : List (Box (d+1))}

theorem balanced (h : Mixed A M) (i : Fin (d+1)) :
    FlareCut.Balanced (singles A i) := by
  intro t
  rw [←Active.Refine.Foot.Mixed.point_count,(projected _ _ _).1]
  exact (localPrice h i _).1

private theorem cold {i : Fin (d+1)} {x : Window d} (u : blocked A i x ≠ 0) :
    Active.count (singles A i) x = 0 ∧ CometCore.bit (singles A i) x = blocked A i x := by
  rw [(projected _ _ _).1,CometCore.bit,(projected _ _ _).2]
  unfold blocked at u ⊢;split at u
  · rename_i a;rw [ite_eq_left a];omega
  omega

/-- A projected edge whose intersection is a proper subset of each end. -/
noncomputable def strict (b c : Box d) : Nat :=
  if inter b c = hit b ∨ inter b c = hit c then 0 else adj b c

noncomputable def clean (x : Window d) (b c : Box d) : Nat :=
  if inter b c = hit b ∨ inter b c = hit c then 0 else lit x b c

theorem cleanTotal (U : List (Box d)) (x : Window d) (c : Active.count U x = 0) :
    duos U (lit x) = duos U (clean x) := by
  have a (b) (m : b ∈ U) : oddHit x b = 0 := by
    have := member (oddHit x) m
    unfold Active.count at c;omega
  have row (b) (m : b ∈ U) (v) (n : v ∈ U) : lit x b v = clean x b v := by
    rw [clean];split
    · rename_i t
      rcases t with e|e
      · rw [lit,trace,e,mass_hit];exact a b m
      · rw [lit,trace,e,mass_hit];exact a v n
    rfl
  have k (V : List (Box d)) (sub : ∀ v ∈ V, v ∈ U) :
      duos V (lit x) = duos V (clean x) := by
    induction V with
    | nil => rfl
    | cons b V ih =>
      have n : ∀ v ∈ V, v ∈ U := fun v m => sub v (List.mem_cons_of_mem _ m)
      rw [duos,duos,ih n];congr 1
      unfold total
      exact congrArg List.sum (List.map_congr_left (fun v m =>
        row b (sub b (List.mem_cons_self ..)) v (n v m)))
  exact k U (fun _ m => m)

theorem cleanCount (U : List (Box d)) :
    census 1 1 (fun x => duos U (clean x)) = 2^d*duos U strict := by
  rw [allPairs,←scale]
  have a (b c : Box d) : census 1 1 (fun x => clean x b c) = 2^d*strict b c := by
    by_cases u : inter b c = hit b ∨ inter b c = hit c
    · simp [clean,strict,u,census_const]
    simp [clean,strict,u,amount]
  simp only [a]

theorem cheaper (U : List (Box d)) : duos U strict ≤ CometInd.edges U := by
  unfold CometInd.edges
  induction U with
  | nil => exact Nat.le_refl _
  | cons b U ih =>
    rw [duos,duos];exact Nat.add_le_add (total_le U _ _ (by
      intro c _;unfold strict;split <;> omega)) ih

theorem axisCut (h : Mixed A M) (i : Fin (d+1))
    {X Y : List (Box d)} (p : (singles A i).Perm (X++Y)) :
    census 1 1 (blocked A i) ≤ 2^d*(duos X strict + duos Y strict) := by
  rw [Nat.mul_add,←cleanCount,←cleanCount,←census_add]
  apply census_mono;intro x
  by_cases a : blocked A i x = 0
  · omega
  obtain ⟨c,b⟩ := cold a
  have z := coldCut (balanced h i) p x c
  have t : Active.count (singles A i) x = Active.count X x + Active.count Y x :=
    splitTotal p (oddHit x)
  rw [b,cleanTotal X x (by omega),cleanTotal Y x (by omega)] at z
  exact z

theorem axisAll (h : Mixed A M) (i : Fin (d+1)) :
    3*census 1 1 (blocked A i) ≤ 2^d*duos (singles A i) strict := by
  rw [←census_mul,←cleanCount]
  apply census_mono;intro x
  by_cases a : blocked A i x = 0
  · omega
  obtain ⟨c,b⟩ := cold a
  have z := FlareCut.marked (balanced h i) x
  rw [c,b,cleanTotal _ _ c] at z;omega

structure Cuts (A : List (Box (d+1))) where
  left : Fin (d+1) → List (Box d)
  right : Fin (d+1) → List (Box d)
  perm : ∀ i, (singles A i).Perm (left i ++ right i)

noncomputable def mono (P : Cuts A) :=
  sumI (fun i => duos (P.left i) strict + duos (P.right i) strict)

noncomputable def allEdges (A : List (Box (d+1))) :=
  sumI (fun i => duos (singles A i) strict)

theorem debtCut (h : Mixed A M) (P : Cuts A) : debt A ≤ 2^d*mono P := by
  unfold debt mono;rw [←sumI_mul]
  exact sumI_mono (fun i => axisCut h i (P.perm i))

theorem debtAll (h : Mixed A M) : 3*debt A ≤ 2^d*allEdges A := by
  unfold debt allEdges;rw [←sumI_mul,←sumI_mul]
  exact sumI_mono (axisAll h)

theorem projectedCut (h : Mixed A M) (P : Cuts A) :
    debt A ≤ 2^d*sumI (fun i => CometInd.edges (P.left i) + CometInd.edges (P.right i)) :=
  Nat.le_trans (debtCut h P) (Nat.mul_le_mul_left _ (sumI_mono fun i =>
    Nat.add_le_add (cheaper (P.left i)) (cheaper (P.right i))))

theorem projectedAll (h : Mixed A M) :
    3*debt A ≤ 2^d*sumI (fun i => CometInd.edges (singles A i)) :=
  Nat.le_trans (debtAll h) (Nat.mul_le_mul_left _ (sumI_mono fun i => cheaper (singles A i)))

/-- Use the better of the two graph prices separately at each axis. -/
noncomputable def cost (P : Cuts A) :=
  sumI (fun i => min (3*(duos (P.left i) strict + duos (P.right i) strict))
    (duos (singles A i) strict))

theorem best (h : Mixed A M) (P : Cuts A) : 3*debt A ≤ 2^d*cost P := by
  unfold debt cost;rw [←sumI_mul,←sumI_mul]
  apply sumI_mono;intro i
  rcases Nat.le_total (3*(duos (P.left i) strict + duos (P.right i) strict))
      (duos (singles A i) strict) with a|a
  · rw [Nat.min_eq_left a,Nat.mul_left_comm (2^d) 3]
    exact Nat.mul_le_mul_left 3 (axisCut h i (P.perm i))
  rw [Nat.min_eq_right a];exact axisAll h i

theorem global (lo : Floor d) (h : Mixed A M) (P : Cuts A)
    {g : Nat} (e : A.length+M.length+g=2^(d+1)) :
    12*(d+1)*g + 5*total A (fun b => d+1-pairs b) ≤
      2*(d+1)*A.length + 2*cost P := by
  have a := HaloAxis.global lo h e
  have b := best h P
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem pressure (lo : Floor d) (h : Mixed A M) (P : Cuts A)
    {g : Nat} (e : A.length+M.length+g=2^(d+1))
    (w : 5*total A pairs ≤ 3*(d+1)*A.length) :
    6*(d+1)*g ≤ cost P := by
  have a := HaloAxis.pressure lo h e w
  have b := best h P
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem sparse (lo : Floor d) (h : Mixed A M) (P : Cuts A)
    (w : 5*total A pairs ≤ 3*(d+1)*A.length)
    (u : cost P < 6*(d+1)) :
    2^(d+1) ≤ A.length+M.length := by
  apply Nat.le_of_not_gt;intro bad
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt bad)
  have a := pressure lo h P e.symm w
  have := Nat.mul_le_mul_left (6*(d+1)) (show 1 ≤ g by omega)
  omega

end Ternary.HaloLiftAxis
