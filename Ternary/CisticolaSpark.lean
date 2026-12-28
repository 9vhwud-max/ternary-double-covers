import Ternary.CisticolaMass

/-! All colours mark the full remainder of the very same lost test. -/
namespace Ternary.Cisticola
open Lower Chart
set_option maxHeartbeats 2790000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {I J : Type} {X Y : Path I} {i : I} {u : Cut} {f : I → Fin d}
variable {Z : Path (Fin d)} {j : Fin (d+1)}

theorem lift_spark (z : Spark (family id (takeCut L j u)) Z) :
    Spark (family id L) ((j,u)::relabel (old j) Z) := by
  obtain ⟨k,m,g⟩ := z
  refine ⟨old j k,List.mem_cons_of_mem _ (relabel_mem.mpr ⟨(k,none),m,rfl⟩),?_⟩
  intro v
  obtain ⟨x,⟨b,hb,rfl⟩,e,t⟩ := g v
  obtain ⟨a,ha,rfl,y⟩ := take_witness hb
  refine ⟨read id a,⟨a,ha,rfl⟩,(old_box a j k).symm.trans e,?_⟩
  intro w hw n
  rcases List.mem_cons.mp hw with rfl|h
  · exact y
  obtain ⟨f,hf,rfl⟩ := relabel_mem.mp h
  have t' : shows f.2 (axis (shrink a j) f.1)=1 :=
    t f hf (fun r => n (congrArg (old j) r))
  rw [old_box] at t'
  exact t'

theorem mark_test {x : Window d} {b : Box d} (z : 0<oddHit x b) (k : Fin d) :
    shows (axis x k) (axis b k)=1 := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    change 0<overlap x.1 b.1 * vol x.2 b.2 % 2 at z
    rw [Nat.mul_mod] at z
    cases k using Fin.cases with
    | zero =>
      change overlap x.1 b.1%2=1
      by_cases y : overlap x.1 b.1%2=0
      · simp [y] at z
      omega
    | succ k =>
      apply ih (x:=x.2) (b:=b.2)
      by_cases y : vol x.2 b.2%2=0
      · simp [y] at z
      unfold oddHit;omega

theorem every_colour (p : FlareCut.Balanced L) (i : Fin (d+1)) (x : Window d)
    (h : Paid L U (KiteFace.star i x)) (b : ¬Paid (singles L i) (singles U i) x)
    (v : Fin 3) : ∃ a∈L, axis a i=.omitOne v ∧ 0<oddHit x (shrink a i) := by
  have q := NovaCover.point p i v x
  unfold Paid at h b
  rw [NovaCover.freeCount] at h
  obtain ⟨c,hc,f⟩ := witness (A:=KiteCore.bucket L i (.omitOne v)) (x:=x) (by omega)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact ⟨a,(List.mem_filter.mp ha).1,of_decide_eq_true (List.mem_filter.mp ha).2,f⟩

end Ternary.Cisticola
