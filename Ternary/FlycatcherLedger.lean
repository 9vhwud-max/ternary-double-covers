import Ternary.FlycatcherTrim

/-! Propagating test failures and counting fresh sheets only at a star. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

def Active (L : List (Box j)) (w : Window j) :=
  bit L w ≠ 0 ∨ total L (mark w) ≠ 0

def Filled (A : List (List (Box j))) (M : List (Box j)) (R : List (Sheet j)) :=
  ∀ w, Omit R w ∨ (∃ C∈A, Active C w) ∨ total M (mark w) ≠ 0

def Solid (A : List (List (Box j))) := ∀ C∈A, Even C

def Narrow (Y : Sheet (j+1) → Prop) :=
  ∀ e, Y e → ∀ f, Y f → e.1=none → f.1=none → e.2=f.2

def Lost (V : List (List (Box (j+1)))) (w : Window j) :=
  (∃ C∈V, carry C w % 2 ≠ 0) ∧ ¬∃ C∈descend none V, Active C w

def Issue (V : List (List (Box (j+1)))) (F : List (Sheet j)) :=
  (∀ w, Lost V w → Omit F w) ∧
    2*groups V+F.length ≤ Greylag.four (fun u => groups (descend u V))

/-- Y records allowed incoming sheets, not the list that must be charged.
The next permissions may depend on the cut and on the current group list. -/
def Funded : {j : Nat} → List (List (Box j)) → (Sheet j → Prop) → Prop
  | 0, _, _ => True
  | d+1, V, Y => Narrow Y ∧ ∃ (F : List (Sheet d)) (Z : Cut → Sheet d → Prop),
    Issue V F ∧ (∀ e∈F, Z none e) ∧
    (∀ e, Y e → ∀ u, admits u e.1=1 → Z u e.2) ∧
    ∀ u, Funded (descend u V) (Z u)

def child (Q : List (Sheet (j+1))) (F : List (Sheet j)) (u : Cut) :=
  cutSheets u Q ++ if u=none then F else []

theorem solid_children (h : Solid V) (u : Cut) : Solid (descend u V) := by
  intro C hc
  obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hc
  exact even_crop (h B hb) u

theorem propagate {R Q : List (Sheet (j+1))} {F : List (Sheet j)}
    (ht : Filled V P R) (hq : ∀ e, e∈Q ↔ e∈R)
    (hf : Issue V F) (u : Cut) :
    Filled (descend u V) (crop u P) (child Q F u) := by
  intro w
  rcases ht (u,w) with ⟨e,he,hx⟩ | ⟨C,hc,ha⟩ | hm
  · obtain ⟨f,hm,hi⟩ := lower_omit (u:=u) (w:=w) (R:=Q) ⟨e,(hq e).mpr he,hx⟩
    exact .inl ⟨f,List.mem_append_left _ hm,hi⟩
  · by_cases hg : u=none → carry C w % 2=0
    · have eq := bit_crop u w hg
      unfold Active at ha
      rw [eq,mark_crop] at ha
      exact .inr (.inl ⟨crop u C,List.mem_map.mpr ⟨C,hc,rfl⟩,ha⟩)
    have hu : u=none := Classical.byContradiction (fun ne => hg (fun h => False.elim (ne h)))
    subst u
    by_cases hp : ∃ D∈descend none V, Active D w
    · exact .inr (.inl hp)
    obtain ⟨f,hm,hi⟩ := hf.1 w ⟨⟨C,hc,fun hz => hg (fun _ => hz)⟩,hp⟩
    exact .inl ⟨f,by simp [child,hm],hi⟩
  · rw [mark_crop] at hm
    exact .inr (.inr hm)

theorem child_sum (Q : List (Sheet (j+1))) (F : List (Sheet j)) :
    Greylag.four (fun u => (child Q F u).length) =
      Greylag.four (fun u => (cutSheets u Q).length)+F.length := by
  simp [Greylag.four,child,Nat.add_assoc]

end Ternary.Flycatcher
