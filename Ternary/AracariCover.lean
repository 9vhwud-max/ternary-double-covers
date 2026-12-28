import Ternary.AracariPure

/-! A full mask meets the pair side of any non-point occurrence. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
open Hazel (sumCuts)
variable {d : Nat} {A U : List (Box (d+1))}

theorem project_mem {L : List (Box (d+1))} {b : Box (d+1)}
    {i : Fin (d+1)} {v : Fin 3} (w : b ∈ L) (t : (axis b i).hit v=1) :
    shrink b i ∈ restrictList L i v := by
  apply List.mem_map.mpr
  exact ⟨b,List.mem_filter.mpr ⟨w,decide_eq_true t⟩,rfl⟩

theorem all_pure (p : C A 0=0) (q : C U (d+1)≠0)
    (f : ∀ i v, 0<C (restrictList U i v) d → (restrictList A i v).length=0) :
    A.length=0 := by
  by_cases y : ∃ b ∈ U, pairs b=d+1
  · obtain ⟨b,w,r⟩ := y
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c t
    have k : pairs c≠0 := by
      intro e
      have l : 1 ≤ C A 0 := by
        simpa [C,e] using Sora.term t (fun z => if pairs z=0 then 1 else 0)
      omega
    have i0 : ∃ i, isPair (axis c i)=1 := by
      by_cases m : ∃ i, isPair (axis c i)=1
      · exact m
      · have s (i) : isPair (axis c i)=0 := by
          have z : isPair (axis c i)≠1 := fun a => m ⟨i,a⟩
          cases u : axis c i <;> simp [u,isPair] at z ⊢
        have g := sumI_pairs c
        simp [s,sumI_zero,k.symm] at g
    obtain ⟨i,x⟩ := i0
    have u := pairs_shrink b i
    have z := pairs_le (shrink b i)
    have e : isPair (axis b i)≤1 := by cases axis b i <;> simp [isPair]
    have j : pairs (shrink b i)=d := by omega
    have mask (s t : Side) (a : isPair s=1) (g : isPair t=1) :
        ∃ v, s.hit v=1 ∧ t.hit v=1 := by
      cases s <;> cases t <;> simp [isPair] at a g
      rename_i h k
      revert h k
      decide
    obtain ⟨v,a,g⟩ := mask (axis b i) (axis c i) (by omega) x
    have l : 0<C (restrictList U i v) d := by
      have lt := Sora.term (project_mem w a) (fun z => if pairs z=d then 1 else 0)
      change 1≤C (restrictList U i v) d
      simpa [C,j] using lt
    have h := project_mem t g
    rw [List.length_eq_zero_iff.mp (f i v l)] at h
    simp at h
  · exact False.elim (q (Sora.vanish (fun b hb => ite_eq_right (fun e => y ⟨b,hb,e⟩))))

end Ternary.Aracari
