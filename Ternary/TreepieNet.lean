import Ternary.BristleheadSharp

/-! Mask coverage of all external nonpoints leaves a deficit of at most one on any path. -/
namespace Ternary.Treepie
open Lower Chart
set_option maxHeartbeats 3230000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
/-- The masks must mark the prescribed windows with an external star.
At level zero they also mark every remaining point. -/
def Net (M : List (Box d)) (X : Path (Fin d)) (e : Nat) :=
  ∀ w, Along X w → (e=0 ∨ External X w) → 0<Active.count M w

def Short (M : List (Box d)) (X : Path (Fin d)) :=
  Valid X ∧ Net M X 1 ∧ mass id M X<2^(d-X.length)

variable {e : Nat}

theorem end_net (h : Net M [] e) (l : e≤1) : 2^d≤M.length+e := by
  have t : CheckAt [] M e := by
    intro w g
    have y : e=0 ∨ External [] w := by
      rcases g with m|⟨i,m⟩
      · exact .inl m
      exact .inr ⟨i,by simp [Free],m⟩
    have := h w (by simp [Along]) y
    unfold Paid;omega
  have p : FlareCut.Balanced ([] : List (Box d)) := by intro x;rfl
  have := (Monal.pure p (by rintro i ⟨_,m,_⟩;contradiction)).plain _ _ l t
  unfold Enough at this
  rw [List.length_nil] at this
  omega

theorem pass (h : Net U ((j,u)::relabel (old j) X) e) : Net (takeCut U j u) X e := by
  intro x t a
  rw [←count_cut]
  apply h _ (lift_along t j u)
  rcases a with y|⟨k,f,z⟩
  · exact .inl y
  exact .inr ⟨old j k,lift_free f j u,(old_window _ _ _ _).trans z⟩

theorem price (s : Valid X) (h : Net M X e) (l : e≤1) :
    2^(d-X.length)≤mass id M X+e := by
  induction d with
  | zero =>
    cases X with
    | nil => rw [mass_empty];exact end_net h l
    | cons a _ => exact Fin.elim0 a.1
  | succ d ih =>
    cases X with
    | nil => rw [mass_empty,List.length_nil,Nat.sub_zero];exact end_net h l
    | cons a Z =>
      obtain ⟨j,u⟩ := a
      obtain ⟨f,b⟩ := List.nodup_cons.mp s
      obtain ⟨X,rfl⟩ := shrink_path j f
      rw [mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
      exact ih (original (old_inj j) b) (pass h)

theorem tight (h : Short M X) : mass id M X+1=2^(d-X.length) := by
  have := price h.1 h.2.1 (by decide)
  have := h.2.2;omega

theorem gap (h : Short M X) : ∃ w, Along X w ∧ Active.count M w=0 := by
  apply Classical.byContradiction
  intro b
  have t : Net M X 0 := by
    intro w y _
    exact Nat.pos_of_ne_zero fun e => b ⟨w,y,e⟩
  have := price h.1 t (by decide)
  have := h.2.2;omega

end Ternary.Treepie
