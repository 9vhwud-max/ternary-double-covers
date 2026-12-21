import Ternary.AuroraCover

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)} {i j k : Fin d}

private theorem combine {k : Fin d} (a : Path L i j) (b : Path L j k) : Path L i k := by
  induction b with
  | nil => exact a
  | step _ e ih => exact .step ih e

theorem agree (u : component L i k = 1) (v : component L j k = 1) :
    component L i = component L j := by
  unfold component at u v
  have a : Path L i k ∧ Path L k i := by split at u <;> grind
  have b : Path L j k ∧ Path L k j := by split at v <;> grind
  have ij := combine a.1 b.2
  have ji := combine b.1 a.2
  funext l
  have r : (Path L i l ∧ Path L l i) ↔ (Path L j l ∧ Path L l j) :=
    ⟨fun s => ⟨combine ji s.1,combine s.2 ij⟩,fun s => ⟨combine ij s.1,combine s.2 ji⟩⟩
  simp [component,r]

theorem fiveGold (w : Five L) (g : Gold L i x) : sumI (component L i) = 5 := by
  obtain ⟨u,s⟩ := g.2
  have := joint_count s.1.1
  have := s.1.2.2.1
  have := s.1.2.2.2.1
  have := w i
  omega

private noncomputable def dedup : Bands d → Bands d
  | [] => []
  | M::R => if M ∈ dedup R then dedup R else M :: dedup R

private theorem trim (R : Bands d) :
    (dedup R).Nodup ∧ ∀ M, M ∈ dedup R ↔ M ∈ R := by
  induction R with
  | nil => simp [dedup]
  | cons M R ih =>
    rw [dedup];split
    · rename_i e
      refine ⟨ih.1,fun N => ?_⟩
      rw [ih.2,List.mem_cons];constructor
      · exact Or.inr
      rintro (rfl|t)
      · exact (ih.2 _).mp e
      exact t
    rename_i e
    exact ⟨List.nodup_cons.mpr ⟨e,ih.1⟩,fun N => by simp only [List.mem_cons,ih.2]⟩

/-- Components meeting an actual gold line. Components with no such line
do not enter the cost, even if they have five axes. -/
noncomputable def atlas (L : List (Box d)) : Bands d :=
  dedup (((List.ofFn (fun i : Fin d => i)).filter
    fun i => decide (∃ x, Gold L i x)).map (component L))

theorem mem_atlas {M : Band d} :
    M ∈ atlas L ↔ ∃ i x, Gold L i x ∧ component L i = M := by
  unfold atlas;rw [(trim _).2,List.mem_map]
  constructor
  · rintro ⟨i,t,rfl⟩
    obtain ⟨x,p⟩ := of_decide_eq_true (List.mem_filter.mp t).2
    exact ⟨i,x,p,rfl⟩
  rintro ⟨i,x,g,rfl⟩
  exact ⟨i,List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true ⟨x,g⟩⟩,rfl⟩

theorem complete (w : Five L) : Covers L (atlas L) := by
  refine ⟨⟨?_,?_⟩,fun i x g => mem_atlas.mpr ⟨i,x,g,rfl⟩⟩
  · intro M m
    obtain ⟨i,x,g,rfl⟩ := mem_atlas.mp m
    exact ⟨fun j => by unfold component;split <;> decide,fiveGold w g⟩
  have n : (atlas L).Nodup := (trim _).1
  apply List.Pairwise.imp_of_mem _ n
  intro M N m p ne k h
  obtain ⟨i,x,g,rfl⟩ := mem_atlas.mp m
  obtain ⟨j,y,t,rfl⟩ := mem_atlas.mp p
  have b : component L j k ≠ 1 := fun s => ne (agree h s)
  unfold component at b ⊢;split at b <;> split <;> grind

theorem axisMax (A : Bands d) (q : Good A) (i : Fin d) :
    total A (fun M => M i) ≤ 1 := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons M A ih =>
    have c := List.pairwise_cons.mp q.2
    have z := (q.1 M (List.mem_cons_self ..)).1 i
    rw [total_cons]
    by_cases t : M i = 1
    · have e : total A (fun N => N i) = 0 := by
        have k : A.map (fun N => N i) = A.map (fun _ => (0:Nat)) :=
          List.map_congr_left (fun N m => c.1 N m i t)
        exact (show total A (fun N => N i) = total A (fun _ => 0) by unfold total;rw [k]).trans
          ((total_const A 0).trans (Nat.zero_mul _))
      omega
    have := ih ⟨fun N m => q.1 N (List.mem_cons_of_mem _ m),c.2⟩;omega

theorem width (A : Bands d) (q : Good A) : 5*A.length ≤ d := by
  have u := sumI_mono (axisMax A q)
  rw [sumI_swap] at u
  have k : A.map sumI = A.map (fun _ => (5:Nat)) :=
    List.map_congr_left (fun N m => (q.1 N m).2)
  have e : total A sumI = total A (fun _ => 5) := by unfold total;rw [k]
  have ones (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumI,ih,Nat.add_comm]
  rw [e,total_const,ones] at u;omega

end Ternary.Aurora
