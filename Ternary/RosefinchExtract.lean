import Ternary.RollerSharp

/-! An integral test indexed by a pattern of singleton positions. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

/-- Extract the coefficient of the set of singleton positions of b. -/
def pick (s : Side) (f : Cut → Int) : Int :=
  match s with
  | .one _ => 2*f none
  | .omitOne _ => f (some 0)+f (some 1)+f (some 2)-f none

def coeff : {j : Nat} → Box j → (Window j → Nat) → Int
  | 0, _, f => f ()
  | j+1, b, f => pick b.1 (fun u => coeff (j:=j) b.2 (fun w => f (u,w)))

theorem coeff_unit (b : Box j) : coeff b (fun _ => 1) = (↑(2^j : Nat) : Int) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [coeff,Nat.pow_succ]
    simp only [ih,pick]
    split <;> omega

theorem coeff_add (b : Box j) (f g : Window j → Nat) :
    coeff b (fun w => f w+g w)=coeff b f+coeff b g := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    rw [coeff,coeff,coeff]
    simp only [ih,pick]
    split <;> omega

theorem coeff_zero (b : Box j) : coeff b (fun _ => 0)=0 := by
  have e := coeff_add b (fun _ => 0) (fun _ => 0)
  simp at e
  omega

def zed : Side → Nat
  | .one _ => 1
  | .omitOne _ => 0

def height : {j : Nat} → Box j → Nat
  | 0, _ => 0
  | _+1, b => zed b.1 + height b.2

def Same (b c : Box j) := ∀ i, zed (axis b i)=zed (axis c i)
def Beyond (b c : Box j) :=
  ∃ i, zed (axis b i)=0 ∧ zed (axis c i)=1

theorem cases_height (h : height b ≤ height c) : Same b c ∨ Beyond b c := by
  suffices Same b c ∧ height b=height c ∨ Beyond b c ∨ height c<height b by
    rcases this with g|e|f
    · exact .inl g.1
    · exact .inr e
    omega
  clear h
  induction j with
  | zero => exact .inl ⟨fun i => Fin.elim0 i,rfl⟩
  | succ j ih =>
    rw [height,height]
    have z (s : Side) : zed s≤1 := by cases s <;> simp [zed]
    have := z b.1;have := z c.1
    by_cases e : zed b.1<zed c.1
    · exact .inr (.inl ⟨0,show zed b.1=0 by omega,show zed c.1=1 by omega⟩)
    rcases ih (b:=b.2) (c:=c.2) with ⟨u,v⟩|⟨i,q,r⟩|w
    · by_cases a : zed b.1=zed c.1
      · refine .inl ⟨fun i => ?_,by omega⟩
        cases i using Fin.cases with
        | zero => exact a
        | succ k => exact u k
      exact .inr (.inr (by omega))
    · exact .inr (.inl ⟨i.succ,q,r⟩)
    exact .inr (.inr (by omega))

end Ternary.Rosefinch
