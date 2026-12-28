import Ternary.RockjumperMain

/-! Two colours have no pure witnesses at a common unmarked window. -/
namespace Ternary.Rockjumper
open Lower Chart
set_option maxHeartbeats 2640000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
open Shoveler
variable {r : Nat} {u : Cut} {C Q : List (Box (d+3))}
def Bare (B : List (Box (d+2))) (y : Cut) (w : Window d) :=
  ∃ v : Fin 3, ∀ i, v≠i → ∀ b∈B, See b y w i → ¬ AllPair b.2.2

theorem trigger_witness (e : Even B) (h : Trigger B P y w) (i : Fin 3) :
    ∃ b∈B, See b y w i := by
  have k := h.1
  rw [←(exchange B none y w).2] at k
  erw [hits_crop (turn B)] at k
  apply Classical.byContradiction
  intro n
  have q : Quiet (turn B) (y,w) i := by
    intro b hb eq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact Classical.byContradiction fun p => n ⟨c,hc,eq,p⟩
  have z := (quiet_parity q k).trans (take_even e (some i) (y,w))
  exact (by decide : (1:Nat)≠0) (h.2.2.symm.trans z)

theorem deficient (f : ¬(common B y ∧ Fulmar.stars w=0)) : Bare B y w := by
  by_cases s : Fulmar.stars w=0
  · have z : ¬ common B y := fun h => f ⟨h,s⟩
    obtain ⟨v,k⟩ := Classical.not_forall.mp z
    refine ⟨v,?_⟩
    intro i n b hb t r
    apply k
    refine ⟨(b.1,b.2.2),take_member hb _ ?_,r,(seen_factor t).1⟩
    rw [Goldcrest.at_letter,t.1]
    simp [Side.hit,n]
  exact ⟨0,fun _ _ _ _ h p => (seen_factor h).2 (pure_zero p (by omega))⟩

def Scar : {d : Nat} → List (Box (d+1)) → List (Box (d+1)) → Prop
  | 0, _, _ => False
  | _+1, B, P =>
      (∃ y w, Trigger B P y w ∧ (∀ i, ∃ b∈B, See b y w i) ∧ Bare B y w) ∨
      ∃ u, Scar (branch u B) (branch u P)

theorem intact (e : Even A) (f : ¬Scar A M) : Shield d A M := by
  induction d with
  | zero => exact fun _ _ => trivial
  | succ d ih =>
    constructor
    · intro y w h
      apply Classical.byContradiction
      intro q
      exact f (.inl ⟨y,w,h,trigger_witness e h,deficient q⟩)
    intro u
    exact ih (take_even e u) (fun n => f (.inr ⟨u,n⟩))

theorem scar (h : Mixed A M) (z : A.length+M.length < 2^(d+1)+live A) :
    Scar A M := by
  apply Classical.byContradiction
  intro b
  exact Nat.not_le_of_gt z (guarded h (intact (even (mixed_even h)) b))

end Ternary.Rockjumper
