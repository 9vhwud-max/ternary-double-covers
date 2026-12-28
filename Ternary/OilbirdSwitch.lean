import Ternary.OilbirdMove

/-! A star converts a free cold label to a sheet, and drops a free warm label. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def flipAt (u : Cut) (s : Option Side) (p : Bool) :=
  if u=none ∧ s=none then !p else p

def Follows (X : Palette (j+1)) (Y : Cut → Palette j) :=
  ∀ p e, X p e → ∀ u, Y u (flipAt u e.1 p) e.2

theorem drop_cold {e : Sheet (j+1)} (m : ∀ b∈B, Matches e b) (w : e.1=none) :
    crop none B=[] := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have t : isPair b.1=1 := by simpa [w] using (m b List.mem_cons_self).1
    have g (s : Side) : isPair s=1 → shows none s≠1 := by
      cases s <;> rename_i a <;> revert a <;> decide
    rw [crop,ite_eq_right (g _ t)]
    exact ih (fun c h => m c (List.mem_cons_of_mem _ h))

theorem cool {X : Palette (j+1)} {Y : Cut → Palette j} (f : Follows X Y)
    (c : Cold X V) (u : Cut) : Cold (Y u) (descend u V) := by
  intro D m a
  obtain ⟨B,b,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,t,n⟩ := c _ b (by rintro rfl;exact a rfl)
  have z : ¬(u=none ∧ e.1=none) := by
    rintro ⟨rfl,w⟩;exact a (drop_cold n w)
  refine ⟨_,by simpa [flipAt,z] using f _ _ t u,?_⟩
  intro x h
  obtain ⟨k,q,rfl⟩ := List.mem_map.mp (crop_sub (B:=B) (C:=B) (fun _ h => h) u h)
  exact (n _ q).2

theorem spend {X : Palette (j+1)} {Y : Cut → Palette j} (f : Follows X Y)
    (c : Cold X V) (b : B∈V) : Shield B (Y none true) := by
  apply one_shield (C:=B) _ (fun _ h => h)
  by_cases z : B=[]
  · exact no_variation (by simp [z,flat])
  obtain ⟨e,t,n⟩ := c _ b z
  exact template_shield n (fun a => by simpa [flipAt,a] using f _ _ t none)

end Ternary.Oilbird
