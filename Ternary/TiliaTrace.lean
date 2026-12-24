import Ternary.TiliaSmall
import Ternary.ElmEight

/-! Recursive parity counts on windows for lists given by their omission words. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open CometCore
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

def axes : Nat → Ax
  | 0 => []
  | d+1 => d :: axes d

def proj : (d : Nat) → W → Point d
  | 0, _ => ()
  | d+1, w => (w d,proj d w)

theorem axes_mem {i d : Nat} : i ∈ axes d ↔ i < d := by
  induction d with
  | zero => simp [axes]
  | succ d ih => rw [axes,List.mem_cons,ih];omega

theorem axes_nodup (d : Nat) : (axes d).Nodup := by
  induction d with
  | zero => exact .nil
  | succ d ih => rw [axes,List.nodup_cons];exact ⟨by simp [axes_mem],ih⟩

theorem axes_len (d : Nat) : (axes d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [axes,ih]

theorem proj_equal (d : Nat) (p : Agree (axes d) x y) : proj d x = proj d y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [axes] at p
    rw [proj,proj,p d List.mem_cons_self,ih (fun k hk => p k (List.mem_cons_of_mem _ hk))]

theorem proj_put (d : Nat) (t : W) (a : Z) :
    proj (d+1) (put t d a) = (a,proj d t) := by
  have e : Agree (axes d) (put t d a) t := by
    intro i hi
    have := axes_mem.mp hi
    exact ite_eq_right (by omega : d ≠ i)
  rw [proj,proj_equal d e,show put t d a d = a from ite_eq_left rfl]

theorem triple_freq (L : Fam) (d : Nat) (t : W) :
    sum3 (fun v => freq (axes d) (cut L d v) t) = 2*freq (axes d) L t := by
  have sub (v : Z) : freq (axes d) (part L d v) t + freq (axes d) (cut L d v) t =
      freq (axes d) L t := FiberPair.split _ _ _ _
  have one : freq (axes d) L t = sum3 (fun v => freq (axes d) (part L d v) t) :=
    FiberPair.split3 _ _ _
  have := sub 0;have := sub 1;have := sub 2
  simp only [sum3] at *;omega

theorem head_freq (L : Fam) (d : Nat) (t : W) (a : Z) :
    freq (axes (d+1)) L (put t d a) = freq (axes d) (cut L d a) t :=
  slice_freq (by simp [axes_mem]) _ _ _

def marks {d : Nat} (f : Point d → Nat) := census 1 1 (fun c => mass c f % 2)

theorem marks_step {d : Nat} (f : Point (d+1) → Nat) :
    marks f = marks (d:=d) (fun t => sum3 fun v => f (v,t)) +
      sum3 (fun v => marks (d:=d) fun t => f (v,t)) := by
  unfold marks sum3
  conv => lhs;rw [census]
  simp only [mass,mass_add,Nat.one_mul,census_add]

theorem realize {d : Nat} (t : Point d) :
    ∃ w, proj d w = t := by
  induction d with
  | zero => exact ⟨fun _ => 0,by cases t;rfl⟩
  | succ d ih =>
    obtain ⟨v,y⟩ := t
    obtain ⟨w,rfl⟩ := ih y
    exact ⟨_,proj_put d w v⟩

end Ternary.Tilia
