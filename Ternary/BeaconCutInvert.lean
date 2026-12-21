import Ternary.BeaconCutPrice

/-! Exact inversion of the three paired-side volumes from the
aggregate volume and the singleton sides. No multiplicity, cover
or component hypothesis on the input list is needed here. -/
namespace Ternary.BeaconCut
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode AuroraDense
open scoped Classical
variable {n d : Nat}


def profile (L : List (Box d)) (y : Window d) := total L (vol y)

def descend (i : Fin (n+1)) (a : Fin 3) (F : Window (n+1) → Nat)
    (R A : List (Box n)) (y : Window n) :=
  (F (extendAt y i none) + 2*profile A y - (profile R y + 2*F (extendAt y i (some a)))) / 2

theorem invert (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) (y : Window n) :
    profile L (extendAt y i none) + 2*profile (bin L i (.one a)) y =
    profile (oddSlice L i none) y + 2*profile L (extendAt y i (some a)) +
    2*profile (bin L i (.omitOne a)) y := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    have o : ∀ v, overlap none (.one v) = 1 := by decide
    have t : ∀ v, overlap none (.omitOne v) = 2 := by decide
    have x (v : Fin 3) : overlap (some a) (.one v) = if v = a then 1 else 0 := by
      by_cases e : v=a <;> simp [overlap,Side.hit,e,Ne.symm]
    have z (v : Fin 3) : overlap (some a) (.omitOne v) = if v = a then 0 else 1 := by
      by_cases e : v=a <;> simp [overlap,Side.hit,e,Ne.symm]
    unfold profile bin oddSlice at ih ⊢
    cases h : axis b i with
    | one v | omitOne v =>
      by_cases e : v = a <;> simp [total_cons,oddSlice_vol,h,e,o,t,x,z] at ih ⊢ <;> omega

theorem descend_eq (L : List (Box (n+1))) (i : Fin (n+1)) (a : Fin 3) :
    descend i a (profile L) (oddSlice L i none) (bin L i (.one a)) =
      profile (bin L i (.omitOne a)) := by
  funext y
  have := invert L i a y
  unfold descend;omega

theorem profile_tariff (L : List (Box d)) :
    tariff (profile L) ≤ L.length := by
  apply tariff_le
  intro y
  induction L with
  | nil => rfl
  | cons b l ih =>
    unfold profile count at ih ⊢
    rw [total_cons,total_cons]
    unfold oddHit at ih ⊢
    omega

theorem root {L : List (Box d)} (h : Double L) :
    profile L = fun y => mass y (fun _ => 2) := by
  funext y
  unfold profile
  rw [← mass_tally, show tally L = (fun _ => 2) from funext h]

end Ternary.BeaconCut
