import Ternary.OilbirdPattern

/-! Keep active groups apart from their outstanding sheets. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


abbrev Palette (j : Nat) := Bool → Sheet j → Prop

/-- False labels are still available to ordinary groups. True labels
are already outstanding exceptions. An empty group needs no label. -/
def Cold (X : Palette j) (A : List (List (Box j))) :=
  ∀ C∈A, C≠[] → ∃ e, X false e ∧ ∀ b∈C, Matches e b

def Bound (X : Palette j) :=
  ∀ ⦃A : List (List (Box j))⦄ ⦃M : List (Box j)⦄ ⦃R : List (Sheet j)⦄,
    Solid A → Cold X A → (∀ e∈R, X true e) → Filled A M R →
    2^j+groups A ≤ Greylag.size A M+R.length

theorem weaker {X Y : Palette j} (g : Bound Y)
    (q : ∀ p e, X p e → Y p e) : Bound X := by
  intro A M R he hc hr h
  refine g he ?_ (fun e t => q _ _ (hr e t)) h
  intro C a b
  obtain ⟨e,x,z⟩ := hc C a b
  exact ⟨e,q _ _ x,z⟩

theorem start {X : Palette j} (h : Family X) (x : ∃ p e, X p e) :
    Bound X := by
  intro A M R he hc hr ht
  have f : Fits A X := by
    intro C c
    by_cases u : C=[]
    · obtain ⟨p,e,z⟩ := x
      exact ⟨p,e,z,by simp [u]⟩
    obtain ⟨e,z,m⟩ := hc C c u
    exact ⟨false,e,z,m⟩
  exact ledger he (secure he (static_track (static_of_agree h f)
    (fun _ m => ⟨_,m,fun _ a => a⟩))) hr ht

def moved (r : Motion j) (A : List (List (Box j))) :=
  A.map (fun C => C.map r.box)

theorem carry_groups (r : Motion j) (A : List (List (Box j))) :
    groups (moved r A)=groups A := by
  induction A with
  | nil => rfl
  | cons C A ih =>
    change Greylag.live (C.map r.box)+groups (moved r A)=Greylag.live C+groups A
    rw [flag_move,ih]

theorem carry_cost (r : Motion j) (A : List (List (Box j))) (M : List (Box j)) :
    Greylag.size (moved r A) (M.map r.box)=Greylag.size A M := by
  simp [Greylag.size,moved,total,Function.comp_def]

end Ternary.Oilbird
