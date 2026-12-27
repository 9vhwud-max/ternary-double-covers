import Ternary.KeaInputs

/-! One offer pays all targets contained in the same singleton class. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Offers (A : List (Box d)) (i y : Fin d) (D : List (Box d)) :=
  ∃ v, ∀ b∈A, axis b i=.omitOne v → (∃ t, axis b y=.one t) → b∈D

theorem pick_offer (i : Fin d) (s : singlesAt A j≤5) :
    ∃ D, D.length≤1 ∧ Offers A i j D := by
  obtain ⟨v,hv⟩ := one_ticket (y:=i) s
  let D := A.filter (fun b => decide (axis b i=.omitOne v ∧ Hawfinch.unit (axis b j)=1))
  have e : D.length=tickets A j i v := by
    unfold D tickets
    rw [←count_filter]
    apply congrArg (total A)
    funext b
    have z := Flare.sizes (axis b j)
    have ht : Hawfinch.unit (axis b j)=0 ∨ Hawfinch.unit (axis b j)=1 := by
      unfold Hawfinch.unit;omega
    rcases ht with a|a <;> simp [a]
  refine ⟨D,by omega,v,?_⟩
  rintro b hb g ⟨u,f⟩
  have a : Hawfinch.unit (axis b j)=1 := by
    unfold Hawfinch.unit
    rw [f,show DawnMix.size (.one u)=1 from side_mass _]
  exact List.mem_filter.mpr ⟨hb,decide_eq_true ⟨g,a⟩⟩

theorem offers (i : Fin d) (T : List (Fin d)) (s : ∀ y∈T, singlesAt A y≤5) :
    ∃ D, D.length≤T.length ∧ ∀ y∈T, Offers A i y D := by
  induction T with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons y T ih =>
    obtain ⟨D,h,e⟩ := ih (fun a ha => s _ (List.mem_cons_of_mem y ha))
    obtain ⟨H,u,v,g⟩ := pick_offer i (s y List.mem_cons_self)
    refine ⟨H++D,by rw [List.length_append,List.length_cons];omega,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with eq|h'
    · subst k
      exact ⟨v,fun b hb a c => List.mem_append.mpr (.inl (g _ hb a c))⟩
    obtain ⟨w,f⟩ := e k h'
    exact ⟨w,fun b hb a c => List.mem_append.mpr (.inr (f _ hb a c))⟩

theorem offer_inside (u : Inside A j k) {i : Fin d} {D : List (Box d)}
    (e : Offers A i k D) : Offers A i j D := by
  obtain ⟨v,t⟩ := e
  exact ⟨v,fun b hb g f => t _ hb g (u _ hb f)⟩

theorem merge {R : Fin d → Prop} (T : List (Fin d)) (s : ∀ y∈T, singlesAt A y≤5)
    (e : ∀ y, R y → Joint A j y → ∃ z∈T, Inside A y z) :
    ∃ D, D.length≤T.length ∧ Sponsors A R j D := by
  obtain ⟨D,u,g⟩ := offers j T s
  refine ⟨D,u,?_⟩
  intro y hy t
  obtain ⟨z,hz,h⟩ := e _ hy t
  obtain ⟨v,hv⟩ := offer_inside h (g z hz)
  exact ⟨v,fun b hb a c => ⟨b,hv _ hb a c,c,fun _ _ _ => rfl⟩⟩

end Ternary.Kea
