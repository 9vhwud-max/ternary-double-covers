import Ternary.CarrierJoint

/-! Count distinct ordered pairs of box values at the charged windows,
not the number of times those pairs were seen. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)}

private theorem pick_once {α : Type} (p : α → Prop) (A : List α) :
    ∃ C : List α, C.Nodup ∧ ∀ x, x ∈ C ↔ x ∈ A ∧ p x := by
  induction A with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a t ih =>
    obtain ⟨C,n,q⟩ := ih
    by_cases h : p a ∧ a ∉ C
    · refine ⟨a::C,List.nodup_cons.mpr ⟨h.2,n⟩,?_⟩
      intro x
      by_cases e : x = a
      · simp [e,h.1]
      simp [e,q]
    refine ⟨C,n,?_⟩
    intro x
    by_cases e : x = a
    · subst x
      simp only [List.mem_cons,true_or,true_and]
      exact ⟨fun m => ((q a).mp m).2,fun g => Classical.byContradiction fun k => h ⟨g,k⟩⟩
    simp [e,q]

def Charged (L : List (Box d)) (e : Box d × Box d) :=
  ∃ x, atRisk L x = 1 ∧ load L x ≠ 0 ∧ atPoint L x = [e.1,e.2]

theorem forty_nine (cov : Double L) (w : Five L) (v : L.length < 2^d) :
    ∃ C : List (Box d × Box d), C.Nodup ∧ (∀ e, e ∈ C ↔ Charged L e) ∧
      (∀ e ∈ C, Fan L e.1 e.2 3) ∧ 49 ≤ C.length ∧
      48 * (2^d-L.length) < C.length ∧ (total C (additional L) = 0 → 97 ≤ C.length) := by
  have fanAt (e) (p : Charged L e) : Fan L e.1 e.2 3 := by
    obtain ⟨x,_,a,h⟩ := p; exact (rated cov w a h).1
  obtain ⟨C,n,p⟩ := pick_once (Charged L) (L.flatMap fun b => L.map fun c => (b,c))
  have list (e) : e ∈ C ↔ Charged L e := by
    rw [p]
    refine ⟨And.right,fun m => ⟨?_,m⟩⟩
    obtain ⟨a,b,_⟩ := supported (fanAt e m)
    exact List.mem_flatMap.mpr ⟨e.1,a,List.mem_map.mpr ⟨e.2,b,rfl⟩⟩
  have h : Covers L C := fun x b c a t q => (list (b,c)).mpr ⟨x,a,t,q⟩
  have r := inventory cov w C h
  have u : total C (additional L) ≤ total C (fun _ => 1) := by
    apply total_le; intro b _; unfold additional; split <;> omega
  rw [total_const] at u
  exact ⟨C,n,list,fun e g => fanAt e ((list e).mp g),by omega,by omega,by omega⟩

end Ternary.Active.Refine.Foot.Offset.Carrier
