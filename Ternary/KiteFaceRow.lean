import Ternary.JadeSlice
import Ternary.HaloLiftAxis

/-! Count actual intersections at windows with one fixed free coordinate. -/
namespace Ternary.KiteFace
open Lower Chart DawnMix HaloAxis SupportCode Beacon CometInd
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2600000
variable {d : Nat} {A M : List (Box (d+1))}

def star (i : Fin (d+1)) (x : Window d) := extendAt x i none

theorem free (x : Window d) (b : Box (d+1)) (i : Fin (d+1)) :
    vol (star i x) b = size (axis b i) * vol x (shrink b i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change overlap x.1 b.1 * vol (star j x.2) b.2 =
        size (axis b.2 j) * (overlap x.1 b.1 * vol x.2 (shrink b.2 j))
      rw [ih,Nat.mul_left_comm]

theorem singleMark (x : Window d) (b : Box (d+1)) (i : Fin (d+1)) :
    oddHit (star i x) b = flag i b * (traceAt i x b % 2) := by
  rw [oddHit,free,HaloAxis.flag,traceAt]
  rcases Flare.sizes (axis b i) with h|h <;> rw [h] <;> omega

theorem marks (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :
    Active.count A (star i x) = R A i x := by
  unfold Active.count R;apply congrArg (total A);funext b;exact singleMark x b i

theorem sumMarks (A : List (Box (d+1))) (i : Fin (d+1)) :
    census 1 1 (fun x => Active.count A (star i x)) = 2^d*total A (flag i) := by
  simp only [marks,(counts A i).2]

/-- Only singleton sides of genuine intersection boxes can contribute. -/
noncomputable def edge (i : Fin (d+1)) (b c : Box (d+1)) :=
  if h : live b c then flag i (Classical.choose (meet h)) else 0

theorem edgeAt {b c a : Box (d+1)} (e : inter b c = hit a) (h : live b c) (i : Fin (d+1)) :
    edge i b c = flag i a := by
  have k (u : Box (d+1)) (k : inter b c = hit u) :
      census 1 1 (fun x => lit (star i x) b c) = 2^d * flag i u := by
    have p (x : Window d) : lit (star i x) b c = flag i u * oddHit x (shrink u i) := by
      rw [lit,trace,k,mass_hit]
      exact singleMark x u i
    simp only [p,census_mul,odd_count,Nat.mul_comm _ (2^d)]
  rw [edge,dite_eq_left h]
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d) ((k _ (Classical.choose_spec (meet h))).symm.trans (k a e))

theorem totalEdge (i : Fin (d+1)) (b c : Box (d+1)) :
    census 1 1 (fun x => lit (star i x) b c) = 2^d * edge i b c := by
  by_cases h : live b c
  · obtain ⟨a,e⟩ := meet h
    have p (x : Window d) : lit (star i x) b c = flag i a * oddHit x (shrink a i) := by
      rw [lit,trace,e,mass_hit]
      exact singleMark x a i
    simp only [p,census_mul,odd_count,edgeAt e h,Nat.mul_comm _ (2^d)]
  simp [vanished h,census_const,edge,h]

noncomputable def proper (i : Fin (d+1)) (b c : Box (d+1)) :=
  if inter b c = hit b ∨ inter b c = hit c then 0 else edge i b c

noncomputable def graph (i : Fin (d+1)) (L : List (Box (d+1))) := duos L (proper i)

theorem totalClean (i : Fin (d+1)) (b c : Box (d+1)) :
    census 1 1 (fun x => HaloLiftAxis.clean (star i x) b c) = 2^d * proper i b c := by
  by_cases u : inter b c = hit b ∨ inter b c = hit c
  · simp [HaloLiftAxis.clean,proper,u,census_const]
  simp only [HaloLiftAxis.clean,proper,ite_eq_right u,totalEdge]

theorem commute {α : Type} (L : List α) (f : Window d → α → α → Nat) :
    census 1 1 (fun x => duos L (f x)) =
      duos L (fun b c => census 1 1 (fun x => f x b c)) := by
  have m (g : Window d → α → Nat) (K : List α) :
      census 1 1 (fun x => total K (g x)) = total K (fun b => census 1 1 (fun x => g x b)) := by
    induction K with
    | nil => simp [census_const]
    | cons b K ih => simp only [total_cons,census_add,ih]
  induction L with
  | nil => simp [duos,census_const]
  | cons b L ih =>
    simp only [duos,census_add,ih]
    rw [m (fun x c => f x b c)]

theorem cost (i : Fin (d+1)) (L : List (Box (d+1))) :
    census 1 1 (fun x => duos L (HaloLiftAxis.clean (star i x))) = 2^d * graph i L := by
  rw [commute L (fun x => HaloLiftAxis.clean (star i x)),graph,←scale]
  simp only [totalClean]

end Ternary.KiteFace
