import Ternary.OspreyWidths

/-! The exceptional vote leaves a degree cap of seven. Each blank must see at least two five-packets. -/
namespace Ternary.Osprey
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

open Dipper
open Wagtail hiding packet

theorem spokes (H : Peak A s o) : sumI (spoke A)=22 := by
  have h := sum_Xij A
  rw [H.c] at h; exact h

theorem cap_seven (H : Peak A s o) (i : Fin 6) : spoke A i≤7 := by
  obtain ⟨f,F⟩ := routing H.toHub
  obtain ⟨a,j,aj,x,t,alt⟩ := odd_edge H.toHub F (by decide) (by rw [H.c])
  let R := residue A s f
  let fee (u : Fin 6) := spoke A u + sumI (R u)+4*(if u=s then 1 else 0)
  have b (u : Fin 6) : 4+4*(if u=j then 1 else 0) ≤ fee u := by
    unfold fee
    by_cases uj : u=j
    · subst u; rw [ite_eq_left rfl]
      have h : R j a=1 := by rw [show R=residue A s f from rfl,residue_rev A s f j a]; simp [residue,x,t]
      have l := sumI_ge (R j) a
      have g : Xij A j a=3 := (Xij_symm A j a).trans x
      unfold spoke
      rcases alt with e|⟨k,D,v⟩
      · rw [ite_eq_left e]; have := sumI_ge (Xij A j) a; omega
      · have := sum_two_le (Xij A j) D.2.1; omega
    rw [ite_eq_right uj]
    by_cases u₀ : u=s
    · rw [ite_eq_left u₀]; omega
    have z := (F u u₀).heavy
    have q := sumI_ge (Xij A u) (f u)
    have g := sumI_ge (R u) (f u)
    have m : R u (f u) = Xij A u (f u) - 2*votes s f u (f u) := rfl
    have w := (vote_price H.toHub F u (f u)).2.2
    unfold spoke; omega
  have tr : sumI (fun u => sumI (R u))=2 := by
    have h := residue_total H.toHub F
    rw [H.c] at h; change plane R=2; unfold R; omega
  have total : sumI fee ≤ sumI (fun u => 4+4*(if u=j then 1 else 0)) := by
    unfold fee
    rw [sumI_add,sumI_add,spokes H,tr,sumI_mul,sumI_delta,sumI_add,p_one,sumI_mul,sumI_delta]
    decide
  have h := each_eq b total i
  unfold fee at h
  by_cases e : i=j
  · subst i
    rw [ite_eq_left rfl] at h
    have h' : R j a=1 := by rw [show R=residue A s f from rfl,residue_rev A s f j a]; simp [residue,x,t]
    have := sumI_ge (R j) a; omega
  rw [ite_eq_right e] at h; omega

theorem small (h : Double B) (a : C B 0=0) :
    69 ≤ 6*C B 2+7*C B 1 := by
  have v := mod32 h
  have u := base_price h
  obtain ⟨x,_,y,z⟩ := free h a
  unfold Petrel.price at x
  have p := Wren.low_parity h
  have r : C B 1=3 ∨ C B 1=5 ∨ C B 1=7 ∨ C B 1=9 ∨ 11≤C B 1 := by omega
  rcases r with b|b|b|b|b
  · have := z b; omega
  · have t : C B 2=6 ∨ 7≤C B 2 := by omega
    rcases t with e|e <;> omega
  · have := y b; omega
  · by_cases w : C B 2=0 <;> omega
  · omega

theorem blank_budget (H : Peak A s o) (hi : i≠s) : 31≤row2 A i+spoke A i := by
  have k := Petrel.line_total A i
  rw [H.lines,H.rest i hi] at k
  have b (v : Z) : 69≤6*C (restrictList A i v) 2+7*C (restrictList A i v) 1 := by
    apply small (restrict_double H.double i v)
    have a := one_cut A i v; rw [H.noPoints,H.rest i hi] at a; omega
  have r : 207 ≤ 6*row2 A i+7*lineSum A (fun B => C B 1) i := by
    have := b 0; have := b 1; have := b 2
    simp only [row2,lineSum,sum3]; omega
  have q := rounds H i
  have := cap_seven H i; omega

end Ternary.Osprey
