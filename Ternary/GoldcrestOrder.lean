import Ternary.GoldcrestMotion

/-! Move the shared free slots of two templates to the end. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

def put : {j : Nat} → Sheet j → Option Side → Sheet (j+1)
  | 0, _, s => (s,())
  | _+1, e, s => (e.1, put e.2 s)

theorem last_tag (e : Sheet j) (s : Option Side) :
    (last j).tag (s,e)=put e s := by
  induction j with
  | zero => cases e; rfl
  | succ j ih =>
    change (e.1,(last j).tag (s,e.2))=(e.1,put e.2 s)
    rw [ih]

theorem put_agree {e f : Sheet j} (p q : Bool) (s : Option Side)
    (h : Agree p e q f) : Agree p (put e s) q (put f s) := by
  induction j generalizing p q with
  | zero => exact ⟨fun _ _ _ _ => rfl,trivial⟩
  | succ j ih =>
    refine ⟨fun hp hq he hf => ?_,ih _ _ h.2⟩
    exact congrArg (fun a => put a s) (h.1 hp hq he hf)

/-- Common free positions can be placed last. Only two input
templates are needed, not a bound on either of their widths. -/
theorem arrange (e f : Sheet j) :
    ∃ r : Motion j, Agree true (r.tag e) true (r.tag f) := by
  induction j with
  | zero => exact ⟨still 0,trivial⟩
  | succ j ih =>
    obtain ⟨r,hr⟩ := ih e.2 f.2
    by_cases h : e.1=none ∧ f.1=none
    · refine ⟨thenDo (behind r) (last j),?_⟩
      change Agree true ((last j).tag (e.1,r.tag e.2)) true ((last j).tag (f.1,r.tag f.2))
      rw [last_tag,last_tag,h.1,h.2]
      exact put_agree _ _ _ hr
    refine ⟨behind r,?_,agree_early hr⟩
    exact fun _ _ he hf => False.elim (h ⟨he,hf⟩)

end Ternary.Goldcrest
