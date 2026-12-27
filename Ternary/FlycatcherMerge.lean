import Ternary.FlycatcherMatch

/-! A direct pairwise criterion for a family of overlapping heads. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

def encountered (p : Bool) (s : Option Side) := if s=none then true else p

/-- Once each template has passed a free slot, another common free slot
requires identical remaining templates. -/
def Agree : {j : Nat} → Bool → Sheet j → Bool → Sheet j → Prop
  | 0, _, _, _, _ => True
  | _+1, p, e, q, f =>
    (p=true → q=true → e.1=none → f.1=none → e.2=f.2) ∧
    Agree (encountered p e.1) e.2 (encountered q f.1) f.2

def Family (X : Bool → Sheet j → Prop) :=
  ∀ p e, X p e → ∀ q f, X q f → Agree p e q f

def Fits (A : List (List (Box j))) (X : Bool → Sheet j → Prop) :=
  ∀ C∈A, ∃ p e, X p e ∧ ∀ b∈C, Matches e b

def advance (X : Bool → Sheet (j+1) → Prop) (p : Bool) (f : Sheet j) :=
  ∃ q e, X q e ∧ encountered q e.1=p ∧ e.2=f

theorem advance_ok {X : Bool → Sheet (j+1) → Prop} (h : Family X) :
    Family (advance X) := by
  rintro _ _ ⟨p,e,hh,rfl,rfl⟩ _ _ ⟨q,f,hl,rfl,rfl⟩
  exact (h p e hh q f hl).2

theorem strip_ok {X : Bool → Sheet (j+1) → Prop} (h : Fits V X) :
    Fits (strip V) (advance X) := by
  intro D hd
  obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨p,e,he,hm⟩ := h C hc
  refine ⟨_,e.2,⟨p,e,he,rfl,rfl⟩,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact (hm b hb).2

theorem static_of_agree {X : Bool → Sheet j → Prop}
    (h : Family X) (hg : Fits A X) : Static A (X true) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    have hn : Narrow (X true) := fun e he f hf => (h true e he true f hf).1 rfl rfl
    refine ⟨hn,advance X true,?_,?_,ih (advance_ok h) (strip_ok hg)⟩
    · exact fun e he => ⟨true,e,he,by simp [encountered],rfl⟩
    intro C hc
    obtain ⟨p,e,he,hm⟩ := hg C hc
    exact template_shield hm (fun hn => ⟨p,e,he,by simp [encountered,hn],rfl⟩)

/-- The head sets may be incomparable and need not be disjoint.
There is one extra unit per nonempty ordinary group. -/
theorem templates {X : Sheet j → Prop} (h : DawnMix.Mixed A.flatten M)
    (he : Solid A) (hx : ∀ e, X e → ∀ f, X f → Agree false e false f)
    (hg : ∀ C∈A, ∃ e, X e ∧ ∀ b∈C, Matches e b) :
    2^j+groups A ≤ A.flatten.length+M.length := by
  let R : Bool → Sheet j → Prop := fun p e => p=false ∧ X e
  have hr : Family R := by
    rintro _ e ⟨rfl,he⟩ _ f ⟨rfl,hf⟩
    exact hx e he f hf
  have hf : Fits A R := by
    intro C hc
    obtain ⟨e,he,hm⟩ := hg C hc
    exact ⟨false,e,⟨rfl,he⟩,hm⟩
  exact certify h he (static_of_agree hr hf)

end Ternary.Flycatcher
