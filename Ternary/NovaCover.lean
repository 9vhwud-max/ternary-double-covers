import Ternary.NovaCoverBase
import Ternary.MintChain

/-! A zero surcharge for an absent pair side gives the checkerboard
bound for the full cover statistic by an induction on dimension. -/
namespace Ternary.NovaCover
open Lower Chart DawnMix HaloAxis SupportCode HaloLiftAxis Active
set_option maxHeartbeats 2500000
variable {d : Nat}

private theorem first (a : Box (d+1)) (i : Fin d) :
    axis (shrink a 0) i = axis a i.succ := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d => rfl

theorem lengths (A : List (Box (d+1))) (i : Fin (d+1)) :
    (singles A i).length + sum3 (fun v => (restrictList A i v).length) = 2*A.length := by
  have e (v : Fin 3) : (restrictList A i v).length = total A (fun b => (axis b i).hit v) := by
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using restrict_total A i v (fun _ => 1)
  simp only [LimeFree.length,sum3,e,←total_plus]
  rw [←total_const]
  apply congrArg (total A);funext b
  have := Flare.sizes (axis b i)
  unfold HaloAxis.flag;simp only [size,tri] at *;omega

theorem checker {A : List (Box d)} (h : ∀ t, tally A t % 2 = 0)
    (no : ∀ i : Fin d, ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v) :
    2*weight A ≤ 2^d*A.length := by
  induction d with
  | zero =>
    have e : 2 * mark A () ≤ A.length := by
      by_cases t : A.length=0
      · rw [List.length_eq_zero_iff.mp t];exact Nat.le_refl _
      have u := h ()
      change total A (fun _ => 1) % 2 = 0 at u
      rw [total_const,Nat.one_mul] at u
      have := (range A ()).2;omega
    simpa [weight,census] using e
  | succ d ih =>
    obtain ⟨v,k⟩ := no 0
    have z : KiteFace.hue A 0 v = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b m
      exact k b (List.mem_filter.mp m).1 (by simpa using (List.mem_filter.mp m).2)
    have c := charge h 0 v
    simp only [z,List.length_nil,Nat.mul_zero,Nat.add_zero] at c
    have r (j : Fin 3) : 2*weight (restrictList A 0 j) ≤ 2^d*(restrictList A 0 j).length := by
      apply ih (LimeProfile.fixed h 0 j)
      intro i
      obtain ⟨w,t⟩ := no i.succ
      refine ⟨w,fun b m => ?_⟩
      obtain ⟨a,e,rfl⟩ := List.mem_map.mp m
      rw [first]
      exact t a (List.mem_filter.mp e).1
    have s : 2*weight (singles A 0) ≤ 2^d*(singles A 0).length := by
      apply ih (LimeFree.evenSingles h 0)
      intro i
      obtain ⟨w,t⟩ := no i.succ
      refine ⟨w,fun b m => ?_⟩
      obtain ⟨a,e,n⟩ := List.mem_flatMap.mp m
      have y : b = shrink a 0 := (List.mem_replicate.mp n).2
      rw [y,first]
      exact t a e
    have := r 0;have := r 1;have := r 2
    have q := Nat.mul_le_mul_left (2^d) (Nat.le_of_eq (lengths A 0))
    rw [split A 0,Nat.pow_succ,Nat.mul_assoc]
    simp only [sum3,Nat.mul_add] at q ⊢;omega

theorem pure {A : List (Box (d+1))} (i : Fin (d+1))
    (all : ∀ b ∈ A, ∃ v, axis b i=.omitOne v) :
    free A i = MintChain.freeBill A i := by
  unfold free MintChain.freeBill
  apply congrArg (census 1 1);funext x
  have y : count A (KiteFace.star i x) = 0 := by
    rw [freeCount,(projected A i x).1]
    have e := total_le A (fun b => HaloAxis.flag i b*(traceAt i x b%2)) (fun _ => 0)
      (fun b m => by
        obtain ⟨v,w⟩ := all b m
        have t : size (.omitOne v)=2 := side_mass (.omitOne v)
        simp [HaloAxis.flag,w,t])
    rw [total_const,Nat.zero_mul] at e
    exact Nat.eq_zero_of_le_zero e
  rw [mark,ite_eq_left y]

end Ternary.NovaCover
