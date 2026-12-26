import Ternary.HoopoeExempt

/-! One witness per colour at every lost window. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

theorem mark_one {x : Window d} {b : Box d} {j : Fin d}
    (p : 0<oddHit x b) (e : axis x j=none) : ∃ t, axis b j=.one t := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    change 0<overlap x.1 b.1 * vol x.2 b.2 % 2 at p
    cases j using Fin.cases with
    | zero =>
      change x.1=none at e
      change ∃ t, b.1=.one t
      rw [e] at p
      cases q : b.1 with
      | one t => exact ⟨t,rfl⟩
      | omitOne t =>
        have ea : ∀ z, overlap none (.omitOne z)=2 := by decide
        rw [q,ea] at p
        omega
    | succ j =>
      apply ih (b:=b.2) (x:=x.2) (j:=j) _ e
      unfold oddHit
      rw [Nat.mul_mod] at p
      by_cases z : vol x.2 b.2 % 2=0
      · simp [z] at p
      omega

theorem witness {x : Window d} (p : 0<Active.count A x) :
    ∃ b∈A, 0<oddHit x b := by
  induction A with
  | nil => exact (Nat.lt_irrefl 0 p).elim
  | cons b A ih =>
    by_cases q : 0<oddHit x b
    · exact ⟨b,List.mem_cons_self,q⟩
    unfold Active.count at p
    rw [total_cons] at p
    obtain ⟨a,h,e⟩ := ih (by unfold Active.count;omega)
    exact ⟨a,by simp [h],e⟩

/-- If the star branch fails, every colour of pair supplies a
mark. Each other star therefore gives a joint witness. -/
theorem loss (p : FlareCut.Balanced L) (i : Fin (d+1)) (x : Window d)
    (h : Paid L U (KiteFace.star i x)) (b : ¬Paid (singles L i) (singles U i) x) :
    Tri L i ∧ ∀ j, axis x j=none → Joint L i (old i j) := by
  have t (v : Fin 3) : ∃ a∈L, axis a i=.omitOne v ∧ 0<oddHit x (shrink a i) := by
    have q := NovaCover.point p i v x
    unfold Paid at h b
    rw [NovaCover.freeCount] at h
    obtain ⟨c,hc,f⟩ := witness (A:=bucket L i (.omitOne v)) (x:=x) (by omega)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact ⟨a,(List.mem_filter.mp ha).1,of_decide_eq_true (List.mem_filter.mp ha).2,f⟩
  constructor
  · intro v
    obtain ⟨a,ha,e,_⟩ := t v
    exact ⟨a,ha,e⟩
  intro j ej v
  obtain ⟨a,ha,e,z⟩ := t v
  refine ⟨a,ha,e,?_⟩
  rw [←old_box]
  exact mark_one z ej

end Ternary.Hoopoe
