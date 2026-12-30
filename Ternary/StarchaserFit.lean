import Ternary.PitohuiMasks

/-! Template inheritance by rows and fixed-letter slices. -/
namespace Ternary.Starchaser
open Lower Chart
set_option maxHeartbeats 5300000
set_option maxRecDepth 5306

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui

variable {E : Sheet (d+1)} {s : Side}

/-- A list with the indicated common template. -/
def Fit (e : Sheet d) (A : List (Box d)) := ∀ b∈A, Matches e b
def Constant (B : List (Box (d+1))) (s : Side) := ∀ b∈B, b.1=s

theorem fit_row (h : Fit E B) : Fit E.2 (Row B) := by
  intro b m
  obtain ⟨r,g,rfl⟩ := List.mem_map.mp m
  exact (h r g).2

theorem fit_crop (h : Fit E B) (a : Fin 3) : Fit E.2 (crop (some a) B) :=
  fun b m => fit_row h b (crop_row B _ m)

theorem fit_free (h : Fit E B) (g : E.1=none) : DoubleSide B := by
  intro b m
  have p := (h b m).1
  cases q : b.1 <;> simp [g,q,isPair,zed] at p ⊢

theorem fit_const (h : Fit E B) (g : E.1=some s) : Constant B s := by
  intro b m;simpa [g] using (h b m).1

theorem const_sum (h : Constant B s) (u : Cut) (w : Window d) :
    total B (vol (d:=d+1) (u,w))=overlap u s*total (Row B) (vol w) := by
  induction B with
  | nil => simp [Row,total]
  | cons c B ih =>
    rw [total_cons,show vol (d:=d+1) (u,w) c=overlap u c.1*vol w c.2 from rfl,
      h c List.mem_cons_self,ih (fun r m => h r (List.mem_cons_of_mem _ m))]
    simp [Row,total_cons,Nat.mul_add]

theorem const_row (h : Constant B s) (p : Twice B) : Twice (Row B) := by
  obtain ⟨a,ha⟩ : ∃ a, s.hit a=1 := by clear h; cases s <;> rename_i v <;> revert v <;> decide
  have e : crop (some a) B=Row B := by
    clear p
    induction B with
    | nil => rfl
    | cons r B ih =>
      rw [crop,h r List.mem_cons_self,at_letter,ha,ite_eq_left rfl,
          ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]
      rfl
  rw [←e]
  exact project_twice p _

end Ternary.Starchaser
