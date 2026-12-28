import Ternary.SungrebeReserve

/-! Canonical templates and replacing their singleton positions by stars. -/
namespace Ternary.Sparrowhawk
open Lower Chart
set_option maxHeartbeats 2670000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

/-- Physical singleton positions and their actual letters. Pair sides are
unspecified, even when the supplied template prescribed a pair. -/
def lid (s : Side) : Option Side := if isPair s=1 then none else some s

def label : {d : Nat} → Box d → Sheet d
  | 0, _ => ()
  | _+1, b => (lid b.1,label b.2)

def Uses (L : List (Box d)) (T : List (Sheet d)) : Prop :=
  ∀ b∈L, ∃ e∈T, Matches e b

def Unique (L : List (Box d)) : Prop :=
  ∀ b∈L, ∀ c∈L, Aligned (label b) (label c) → label b=label c

theorem own (b : Box d) : Matches (label b) b := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ⟨?_,ih _⟩
    simp only [label,lid]
    split <;> simp_all

theorem normalize (h : Matches e b) : label b=widen e := by
  induction d with
  | zero => rfl
  | succ d ih =>
    apply Prod.ext _ (ih h.2)
    have hs := h.1
    simp only [label,widen,lid]
    cases hx : e.1 with
    | none => simp [hx] at hs; simp [hs,admits]
    | some t =>
      simp [hx] at hs
      rw [hs]
      clear hs hx
      cases t <;> rename_i i <;> revert i <;> decide

theorem standard (h : Uses L T) : Uses L (T.map widen) := by
  intro b hb
  obtain ⟨e,he,hm⟩ := h b hb
  exact ⟨widen e,List.mem_map.mpr ⟨e,he,rfl⟩,by rw [←normalize hm]; exact own b⟩

def pairs : {d : Nat} → Box d → Nat
  | 0, _ => 0
  | _+1, b => isPair b.1+pairs b.2

def veil : {d : Nat} → Box d → Window d → Window d
  | 0, _, _ => ()
  | _+1, b, w => (if isPair b.1=1 then w.1 else none,veil b.2 w.2)

def factor : {d : Nat} → Box d → Window d → Nat
  | 0, _, _ => 1
  | _+1, b, w =>
    (if isPair b.1=1 then 1 else overlap w.1 b.1)*factor b.2 w.2

end Ternary.Sparrowhawk
