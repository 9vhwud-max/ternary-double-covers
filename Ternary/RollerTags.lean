import Ternary.RollerThin

/-! Remove permissions that cannot survive the prescribed cut. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

def newly : List (Sheet (j+1)) → List (Sheet j)
  | [] => []
  | e::L => if e.1=none then e.2::newly L else newly L

def incoming (u : Cut) (E R : List (Sheet (j+1))) :=
  child R (newly E) u

theorem newly_mem {e : Sheet (j+1)} (h : e∈E) (q : e.1=none) :
    e.2 ∈ newly E := by
  induction E with
  | nil => cases h
  | cons f E ih =>
    rcases List.mem_cons.mp h with rfl|a
    · simp [newly,q]
    rw [newly];split <;> simp [ih a]

theorem empty_branch {u : Cut} {e : Sheet (j+1)}
    (ht : ∀ b∈B, Matches e b) (h : admits u e.1≠1) : crop u B=[] := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have q := (ht b List.mem_cons_self).1
    have h' : shows u b.1≠1 := by
      cases t : e.1 with
      | some s =>
        have eq : b.1=s := by simpa [t] using q
        rw [eq];simpa [t,admits] using h
      | none =>
        have g : isPair b.1=1 := by simpa [t] using q
        cases u with
        | some v => simp [t,admits] at h
        | none =>
          have hx : ∀ s, isPair s=1 → shows none s≠1 := by
            intro s;cases s <;> rename_i x <;> revert x <;> decide
          exact hx _ g
    rw [crop,ite_eq_right h']
    exact ih (fun c hc => ht c (List.mem_cons_of_mem _ hc))

theorem next_tags (ht : Tags E V) (u : Cut) :
    Tags (cutSheets u E) (descend u V) := by
  intro D hd ne
  obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hd
  obtain ⟨e,he,hm⟩ := ht _ hb (by rintro rfl; exact ne rfl)
  have hr : admits u e.1=1 := Classical.byContradiction (fun h => ne (empty_branch hm h))
  refine ⟨_,cut_mem.mpr ⟨_,he,hr,rfl⟩,?_⟩
  intro x hx
  obtain ⟨b,t,rfl⟩ := List.mem_map.mp (crop_sub (B:=B) (C:=B) (fun _ h => h) u hx)
  exact (hm _ t).2

theorem permission (ht : Tags E V) (hb : B∈V) :
    Shield B (fun e => e∈newly E) := by
  apply one_shield (C:=B) _ (fun _ h => h)
  by_cases z : B=[]
  · exact no_variation (by simp [z,flat])
  obtain ⟨e,t,m⟩ := ht _ hb z
  exact template_shield m (newly_mem t)

end Ternary.Roller
